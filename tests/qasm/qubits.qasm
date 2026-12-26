// Qubits: registers, parts of them, aliases, and gates that know theirs only when the program runs. Every bit of `ok` has to be 1.
OPENQASM 3.0;
include "stdgates.inc";
bit[32] ok;
qubit[10] two;
qubit[2] one;
qubit single;
x two[{0, 3, 5}];
ok[0] = measure two == "0000101001";
let concatenated = one ++ two;
let first = concatenated[0];
let last = concatenated[-1];
x first; x last;
ok[1] = measure one == "01" && measure two[9] == 1;
let selection = two[{0, 3, 5}];
ok[2] = measure selection == "111";
let every_second = concatenated[0:2:11];
ok[3] = measure every_second == "000011";
let last_three = two[-4:-1];
x last_three;
ok[4] = measure two == "0111101001";
reset two; reset one;
let both = one ++ last_three;
cx single, both;
x single;
cx single, both;
ok[5] = measure both == "111111" && measure two == "1111000000";
cx one, two[0:1];
ok[6] = measure two[0:2] == "011";
uint i = 1;
x two[i]; x two[i + 1]; x two[i - 2];
ok[7] = measure two == "0111000101";
bit[10] c;
c[i + 1] = measure two[i + 1];
ok[8] = c == "0000000100";
c[i] = 1; c[i + 1] = 1;
measure two[2:3] -> c[4:5];
ok[9] = c == "0000010110";
reset two;
for uint k in [0:9] { if (k % 3 == 0) x two[k]; }
ok[10] = measure two == "1001001001";
def swapped(qubit[4] a, qubit[4] b) { for int k in [0:3] swap a[k], b[3 - k]; }
swapped(two[0:3], two[6:9]);
ok[11] = measure two == "1001001001";
x two[0];
swapped(two[0:3], two[6:9]);
ok[12] = measure two == "0001001001";
def controlled(qubit[3] a, qubit b) { ctrl(3) @ x a[0], a[1], a[2], b; }
reset two;
x two[4:6];
controlled(two[4:6], two[0]);
controlled(two[5:7], two[1]);
ok[13] = measure two == "0001110001";
negctrl @ ctrl(2) @ x two[9], two[4], two[5], two[8];
negctrl(2) @ x two[9], two[4], two[7];
ok[14] = measure two == "0101110001";
int power = 3;
angle[8] quarter = pi / 4;
reset single;
h single;
for int k in [1:power] { phase(quarter) single; }
p(quarter) single;
h single;
ok[15] = measure single == 1;
float theta = pi;
ry(theta) single;
ok[16] = measure single == 0;
rx(theta / 2) single; rx(theta / 2) single;
ok[17] = measure single == 1;
pow(power) @ x single;
inv @ pow(power - 1) @ x single;
ok[18] = measure single == 0;
gate kick(a, b) q0, q1 { ctrl @ ry(a) q0, q1; ry(b * 2) q1; inv @ s q1; }
x two[9];
kick(theta, theta / 2) two[9], single;
ok[19] = measure single == 0;
inv @ kick(theta, 0) two[9], single;
ok[20] = measure single == 1;
gate turn(a) q0 { ry(a / 2) q0; ry(a / 2) q0; }
ctrl @ pow(2) @ turn(theta / 2) two[8], single;
ctrl @ pow(6) @ turn(theta / 2) two[8], single;
ok[21] = measure single == 1;
reset two;
for int k in [0:7] { h two[k]; }
for int k in [0:7] { h two[k]; }
ok[22] = measure two == 0;
h two; cx two[0:4], two[5:9]; cx two[0:4], two[5:9]; h two;
ok[23] = measure two == 0;
reset $0;
x $0; cx $0, $5; cx $5, $2;
ok[24] = measure $0 == 1 && measure $2 == 1 && measure $5 == 1;
bit[3] results = measure two[7:9];
ok[25] = results == 0;
qubit[1] small;
x small;
ok[26] = measure small == "1" && measure small[0] == 1;
cx small, single;
ok[27] = measure single == 0;
int turns = 0;

gphase(pi);
ctrl @ gphase(pi) two[0];
ok[28] = 1; ok[29] = 1; ok[30] = 1; ok[31] = 1;
