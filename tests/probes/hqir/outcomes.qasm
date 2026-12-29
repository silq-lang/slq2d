// hqir --qasm outcomes.slq
include "stdgates.inc";
bit m0;
bit m1;
bit m2;
qubit[6] q;

h q[0];
m0 = measure q[0];
reset q[0];
if (m0) {
	h q[0];
}
m1 = measure q[0];
reset q[0];
if (m0 && m1) {
	x q[2];
}
h q[3];
if (!m1) {
	x q[4];
}
h q[5];
m2 = measure q[5];
reset q[5];
if (m2) {
	swap q[4], q[3];
}
x q[5];
swap q[0], q[5];
swap q[1], q[2];
swap q[2], q[5];
swap q[3], q[5];
swap q[4], q[5];
