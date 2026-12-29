// hqir -O3 --qasm --use-mbu byproduct.slq
include "stdgates.inc";
bit m0;
bit m1;
bit mbu2;
bit mbu3;
bit mbu4;
qubit[8] q;

h q[0];
h q[1];
h q[2];
h q[3];
h q[4];
m0 = measure q[4];
reset q[4];
ccx q[3], q[0], q[4];
ccx q[1], q[2], q[4];
ccx q[2], q[0], q[5];
if (m0) {
	x q[6];
}
negctrl @ x q[5], q[6];
ccx q[6], q[4], q[7];
h q[4];
mbu2 = measure q[4];
if (mbu2) {
	x q[4];
}
h q[6];
mbu4 = measure q[6];
if (mbu4) {
	x q[6];
	z q[5];
}
h q[5];
mbu3 = measure q[5];
if (mbu3) {
	x q[5];
	cz q[2], q[0];
}
if (mbu2) {
	cz q[1], q[2];
	cz q[3], q[0];
}
h q[4];
m1 = measure q[4];
reset q[4];
swap q[4], q[7];
