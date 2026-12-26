// Runs a program of OpenQASM in qblaze: the table that slq2d makes of it (`slq2d --emit-d=x.d x.qasm` writes x.words, if
// the program is nothing but a table; see `qaLoad` and `qaRun` in qasm2d.d). See bench/qasm.py.
//     T=1 words x.words [SECONDS]
use qblaze::*;
use std::time::Instant;

fn q(i: u32) -> Qubit { Qubit::from_index(i as usize) }
type M = [f64; 8];
fn arg(re: f64, im: f64) -> f64 { im.atan2(re) }
struct Run { s: Simulator, mem: Vec<u64>, rnd: u64, ops: usize, t0: Instant, limit: f64 }
impl Run {
    fn next(&mut self) -> u64 { self.rnd ^= self.rnd << 13; self.rnd ^= self.rnd >> 7; self.rnd ^= self.rnd << 17; self.rnd }
    fn u3(&mut self, t: u32, th: f64, ph: f64, la: f64) { self.s.u3(q(t), U3::new(Angle::from_radians(th), Angle::from_radians(ph), Angle::from_radians(la))); }
    fn gate(&mut self, m: &M, t: u32, under: &[u32]) {
        self.ops += 1;
        if self.ops & 63 == 0 && self.t0.elapsed().as_secs_f64() > self.limit { println!("over the limit after {} gates", self.ops); std::process::exit(3); }
        let c: Vec<ControlItem> = under.iter().map(|&u| ControlItem::new(q(u & 0x7fffffff), u >> 31 == 0)).collect();
        let zero = |a: f64, b: f64| a == 0.0 && b == 0.0;
        // U = e^iγ (cos θ/2, −e^iλ sin θ/2; e^iφ sin θ/2, e^i(φ+λ) cos θ/2)
        let (ca, sa) = (m[0].hypot(m[1]), m[4].hypot(m[5]));
        let th = 2.0 * sa.atan2(ca);
        let (g, ph, la);
        if zero(m[0], m[1]) { g = 0.0; ph = arg(m[4], m[5]); la = arg(-m[2], -m[3]); }
        else { g = arg(m[0], m[1]); ph = if zero(m[4], m[5]) { 0.0 } else { arg(m[4], m[5]) - g }; la = if zero(m[4], m[5]) { arg(m[6], m[7]) - g } else { arg(-m[2], -m[3]) - g }; }
        if c.is_empty() { self.u3(t, th, ph, la); return; }
        let ctl: Control = c.iter().copied().collect();
        if *m == [0.0, 0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0] { self.s.ctl_x(&ctl, q(t)); return; }
        if zero(m[2], m[3]) && zero(m[4], m[5]) {
            if g != 0.0 { self.s.ctl_phase(&ctl, Angle::from_radians(g)); }
            if la != 0.0 { let mut d = c.clone(); d.push(ControlItem::new(q(t), true)); self.s.ctl_phase(&d.into_iter().collect(), Angle::from_radians(la)); }
            return;
        }
        // Under conditions: C, X, B, X, A, and a phase.
        self.u3(t, 0.0, 0.0, (la - ph) / 2.0);
        self.s.ctl_x(&ctl, q(t));
        self.u3(t, -th / 2.0, 0.0, -(ph + la) / 2.0);
        self.s.ctl_x(&ctl, q(t));
        self.u3(t, th / 2.0, ph, 0.0);
        self.s.ctl_phase(&ctl, Angle::from_radians(g + (ph + la) / 2.0));
    }
    fn measure(&mut self, t: u32) -> bool { let b = self.next(); self.s.measure(q(t), b).0 }
    fn run(&mut self, c: &[u32], map: &[u32], ms: &[M], subs: &[u32]) {
        let at = |x: u32| if map.is_empty() { x } else { map[(x & 0x7fffffff) as usize] | x & 0x80000000 };
        let mut p = 0;
        while p < c.len() {
            let n = (c[p] >> 8) as usize;
            match c[p] & 255 {
                1 => { let u: Vec<u32> = c[p + 3..p + 3 + n].iter().map(|&x| at(x)).collect(); self.gate(&ms[c[p + 1] as usize], at(c[p + 2]), &u); p += 3 + n; }
                2 => p += 2,
                3 => { self.s.ctl_swap(&Control::always(), q(at(c[p + 1])), q(at(c[p + 2]))); p += 3; }
                4 => { self.run(&subs[c[p + 1] as usize..c[p + 2] as usize], &c[p + 3..p + 3 + n], ms, subs); p += 3 + n; }
                5 => { for k in 0..n { let v = self.measure(c[p + 1 + k]); let a = c[p + 1 + n + k]; if a != u32::MAX { let (w, b) = ((a >> 6) as usize, a & 63); self.mem[w] = self.mem[w] & !(1 << b) | (v as u64) << b; } } p += 1 + 2 * n; }
                6 => { for k in 0..n { let t = c[p + 1 + k]; if self.measure(t) { self.s.u3(q(t), U3::X); } } p += 1 + n; }
                7 => { let mask = c[p + 2] as u64 | (c[p + 3] as u64) << 32; let value = c[p + 4] as u64 | (c[p + 5] as u64) << 32; let holds = (self.mem[c[p + 1] as usize] & mask) == value; p += 7 + if holds != (n != 0) { 0 } else { c[p + 6] as usize }; }
                8 => p += 2 + c[p + 1] as usize,
                9 => return,
                10 => { let mask = c[p + 2] as u64 | (c[p + 3] as u64) << 32; let value = c[p + 4] as u64 | (c[p + 5] as u64) << 32; let w = c[p + 1] as usize; self.mem[w] = self.mem[w] & !mask | value; p += 6; }
                x => panic!("operation {}", x),
            }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let b = std::fs::read(&a[1]).unwrap();
    let w: Vec<u32> = b.chunks(4).map(|x| u32::from_le_bytes(x.try_into().unwrap())).collect();
    let mut at = 10;
    let ms: Vec<M> = (0..w[3] as usize).map(|k| { let mut m = [0.0; 8]; for j in 0..8 { let i = 10 + 16 * k + 2 * j; m[j] = f64::from_bits(w[i] as u64 | (w[i + 1] as u64) << 32); } m }).collect();
    at += 16 * w[3] as usize;
    let table = &w[at..at + w[4] as usize]; at += w[4] as usize;
    let subs = &w[at..at + w[5] as usize];
    let mut cfg = Config::default();
    cfg.threads = std::env::var("T").ok().map(|x| x.parse().unwrap()).unwrap_or(1);
    cfg.max_qubit = q(w[1].max(1) - 1);
    let mut r = Run { s: Simulator::new(cfg), mem: vec![0; w[2] as usize], rnd: 88172645463325252, ops: 0, t0: Instant::now(), limit: a.get(2).map(|x| x.parse().unwrap()).unwrap_or(1e9) };
    r.t0 = Instant::now();
    r.run(table, &[], &ms, subs);
    r.s.flush();
    let t = r.t0.elapsed().as_secs_f64();
    let rows = r.s.iter().count();
    println!("{:.6} s, {} gates, {} rows at the end", t, r.ops, rows);
}
