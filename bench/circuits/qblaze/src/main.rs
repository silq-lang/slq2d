// The circuits of ../arr.slq, ../qft.slq and ../grover.slq for qblaze, gate by gate.
//
//     cargo run --release -- arr 20 8
//
// prints the time from the first gate to the last measurement. T sets the number of threads (1 if it is not given).
use qblaze::*;
use std::time::Instant;

fn q(i: usize) -> Qubit { Qubit::from_index(i) }
fn ctl(items: &[(usize, bool)]) -> Control { items.iter().map(|&(i, v)| ControlItem::new(q(i), v)).collect() }
fn measure_all(s: &mut Simulator, n: usize) -> u64 {
    let mut r = 0u64;
    for i in 0..n {
        let bias = 0x9e3779b97f4a7c15u64.wrapping_mul(i as u64 + 1);
        if s.measure(q(i), bias).0 { r |= 1 << i; }
    }
    r
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: usize = a[2].parse().unwrap();
    let rounds: usize = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(1);
    let threads: usize = std::env::var("T").ok().map(|x| x.parse().unwrap()).unwrap_or(1);
    let mut cfg = Config::default();
    cfg.threads = threads;
    let mut s = Simulator::new(cfg);
    let t0 = Instant::now();
    let pi = std::f64::consts::PI;
    let r = match a[1].as_str() {
        // Controlled X along a chain, a phase on each qubit, H on each qubit, round after round.
        "arr" => {
            for i in 0..n { s.u3(q(i), U3::H); }
            for _ in 0..rounds {
                for i in 0..n - 1 { s.ctl_x(&ctl(&[(i, true)]), q(i + 1)); }
                for i in 0..n { s.ctl_phase(&ctl(&[(i, true)]), Angle::PI_1_4); }
                for i in 0..n { s.u3(q(i), U3::H); }
            }
            measure_all(&mut s, n)
        }
        // A Fourier transform of 1 and its inverse.
        "qft" => {
            s.u3(q(0), U3::X);
            for k in 0..n / 2 { s.ctl_swap(&Control::always(), q(k), q(n - k - 1)); }
            for k in 0..n {
                s.u3(q(k), U3::H);
                for l in k + 1..n { s.ctl_phase(&ctl(&[(l, true), (k, true)]), Angle::from_radians(pi * 0.5f64.powi((l - k) as i32))); }
            }
            for k in (0..n).rev() {
                for l in (k + 1..n).rev() { s.ctl_phase(&ctl(&[(l, true), (k, true)]), Angle::from_radians(-pi * 0.5f64.powi((l - k) as i32))); }
                s.u3(q(k), U3::H);
            }
            for k in (0..n / 2).rev() { s.ctl_swap(&Control::always(), q(k), q(n - k - 1)); }
            measure_all(&mut s, n)
        }
        // Grover's search for 12345 mod 2^n.
        "grover" => {
            let target = 12345usize % (1 << n);
            let hit: Vec<(usize, bool)> = (0..n).map(|i| (i, target >> i & 1 == 1)).collect();
            let zero: Vec<(usize, bool)> = (0..n).map(|i| (i, false)).collect();
            for i in 0..n { s.u3(q(i), U3::H); }
            for _ in 0..rounds {
                s.ctl_phase(&ctl(&hit), Angle::PI);
                for i in 0..n { s.u3(q(i), U3::H); }
                s.ctl_phase(&ctl(&zero), Angle::PI);
                for i in 0..n { s.u3(q(i), U3::H); }
            }
            measure_all(&mut s, n)
        }
        _ => panic!("arr, qft or grover"),
    };
    println!("{} {}: {:.4} s, result {}", a[1], n, t0.elapsed().as_secs_f64(), r);
}
