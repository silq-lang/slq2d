// Conditions, loops and subroutines. Every bit of `ok` has to be 1.
OPENQASM 3.0;
include "stdgates.inc";
output bit[40] ok;
int[32] b = 0;
for int[32] i in {1, 5, 10} { b += i; }
ok[0] = b == 16;
b = 0;
for int i in [0:2:20] b += i;
ok[1] = b == 110;
b = 0;
for uint[64] i in [4294967296:4294967306] { b += 1; }
ok[2] = b == 11;
b = 0;
for int i in [5:-2:0] { b = b * 10 + i; }
ok[3] = b == 531;
for int i in [1:0] { b = 0; }
ok[4] = b == 531;
array[float[64], 4] my_floats = {1.2, -3.4, 0.5, 9.8};
float sum = 0;
for float[64] f in my_floats { sum += f; f = 0; }
ok[5] = sum - 8.1 < 1e-12 && sum - 8.1 > -1e-12;
int[32] i = 0;
int seen = 0;
while (i < 10) {
	i += 1;
	if (i == 2) { continue; }
	if (i == 4) { break; }
	seen += i;
}
ok[6] = i == 4 && seen == 4;
int ii = 100;
{
	ii *= 2;
	int ii = 1;
	ii *= 2;
	ok[7] = ii == 2;
}
ii *= 2;
ok[8] = ii == 400;
if (true) { int ii = 1; ii += 1; }
ok[9] = ii == 400;
int r = 0;
for int k in [1:3] for int l in [k:3] { if (l == 3 && k == 2) break; r = r * 10 + l; }
ok[10] = r == 12323;
int sw = 15;
int got = 0;
switch (sw) { case 1, 3, 5 { got = 1; } case 2, 15 { got = 2; } default { got = 3; } }
ok[11] = got == 2;
const int A = 0;
const int B = 1;
switch (B + 7) { case A { got = 4; } case B { got = 5; } case B + 1 { got = 6; } default { got = 7; } }
ok[12] = got == 7;
switch (sw) { case 1 { got = 9; } }
ok[13] = got == 7;
for int k in [0:5] { switch (k) { case 3 { break; } default { got += 1; } } }
ok[14] = got == 10;
def fac(uint n) -> uint { if (n <= 1) return 1; return n * fac(n - 1); }
ok[15] = fac(10) == 3628800;
def early(int n) -> int { for int k in [0:n] { if (k * k > n) return k; } return -1; }
ok[16] = early(17) == 5 && early(-1) == -1;
int counter = 0;
def nothing(int n) { if (n > 0) return; int m = 3; }
nothing(4);
def twice(int n, float x) -> float { return n * x; }
ok[17] = twice(2, 1.5) == 3 && twice(3, 2) == 6.0;
def parity(bit[5] c) -> bit { bit p; for int k in [0:4] { p ^= c[k]; } return p; }
ok[18] = parity("10110") == 1 && !parity("11000");
b = -1;
if (b > 0) { ok[19] = 0; } else if (b < 0) { ok[19] = 1; } else { ok[19] = 0; }
ok[20] = b > 0 || b == -1;
int calls = 0;
qubit[4] q;
def flipped(qubit a) -> bit { x a; return measure a; }
ok[21] = flipped(q[0]) && !(false && flipped(q[0])) && measure q[0] == 1;
ok[22] = true || flipped(q[0]);
ok[23] = measure q[0] == 1;
bit[4] m;
for uint k in [0:3] { m[k] = flipped(q[k]); }
ok[24] = m == "1110";
def many(qubit[3] a, bit[3] c) -> bit[3] { for int k in [0:2] { if (c[k]) x a[k]; } return measure a; }
ok[25] = many(q[1:3], "101") == "010";
ok[26] = many(q[{3, 2, 1}], "111") == "101";
m = measure q;
ok[27] = m == "1010";
int steps = 0;
bit coin = 1;
while (coin) { reset q[0]; h q[0]; coin = measure q[0]; steps += 1; }
ok[28] = steps >= 1 && !coin;
ok[29] = measure q[0] == 0;
for int k in [0:3] { let one = q[k]; reset one; if (k == 2) { x one; } }
ok[30] = measure q == "0100";
uint n8 = 3;
b = 0;
for uint k in [0:n8 - 1] { b += int(k); }
ok[31] = b == 3;
n8 = 0;
for uint k in [0:n8 - 1] { b += 100; }
ok[32] = b == 3;
b = 0;
for int k in [n8 + 1:n8 + 3] for int l in {k, 2 * k} { b += l; }
ok[33] = b == 18;
def alias_in(qubit[4] a) -> bit { let c = a[1:2]; x c[0]; let d = c ++ a[{0}]; return measure d[0]; }
ok[34] = alias_in(q) == 1;
ok[35] = measure q[1] == 1;
int[8] small = 0;
for int[8] k in [100:130] { small += 1; if (small > 40) break; }
ok[36] = small == 31;
ok[37] = 1; ok[38] = 1;
if (ok[37] && ok[38]) { ok[39] = 1; }
end;
ok[0] = 0;
