# Residue-block and bounded-coefficient conductor for the snug variant

This targets the open 2,3,5-snug variant of Erdős #123, not the already
resolved d-completeness theorem. Base 6bd1b8aa0acb27c2ecc3c45ddb2689f49fe1e0eb.
The literal IsSnug definition is copied independently from the statement.
Smooth235 is proved equal to its power-submonoid formulation. No ported
proof code is imported.

A concurrent modular-switch-chain branch (8a3e97619b0dfcdecd97073b49cc51c569f57ba1)
also develops a residue-net interval ladder. The overlap is acknowledged;
the additional formulation here works with arbitrary subset-sum carriers,
not a specified switch matching, and proves a stronger symmetric bounded
two-AP conductor using CRT and coefficient-box reflection.

For disjoint carriers A,B in one common snug window, APBlock A a d I
means every a+di (0<=i<=I) is realized by a subset of A. ResidueNet B b d H
means every residue modulo d has a B-subset-sum representative in [b,b+H].
Their union realizes every n in [a+b+H,a+b+dI]. Shared carrier elements
are excluded by disjointness; mere coprimality of the strides does not
certify a subset construction.

The stronger theorem ap_pair_center uses two AP blocks with coprime
positive strides d,e, I>=e-1 and J>=d-1. Put F=(d-1)(e-1). Their union
realizes every integer in the symmetric conductor interval

    [a+b+F, a+b+dI+eJ-F].

Proof: CRT chooses the unique representative ej, j<d, congruent to
the target modulo d. At the lower conductor an overshoot would be
positive and less than d, impossible. This supplies bounded coefficients
for targets <=dI. Swap the strides if <=eJ. Otherwise reflect both
coefficients in their finite boxes. This is elementary bounded-coin
arithmetic, not a mathematical priority claim.

Kernel example: A={48,50,60,64}, B={54,72,75}, all smooth in [48,76.8).
Their APs are 108+2i, i=0..3 and 126+3j, j=0..1. The basic residue
bridge covers 237..240; the stronger conductor covers all 236..241
with epsilon=3/5. The example uses only four summands per representation.
The gcd obstruction is also proved: a nontrivial common divisor of
B and d forbids a full residue net (for d>0).

The ladder theorem covers every sufficiently large n if common-window
certificates have successive overlapping or touching integer intervals,
positive first lower endpoint, and cofinal upper endpoints. This is
a sufficient condition, not a claim that such ladders exist for
arbitrarily narrow smooth windows. The actual remaining arithmetic
task is to construct unbounded overlapping smooth AP blocks with
coprime strides and sufficient coefficient lengths, or residue nets
with spread smaller than the AP span. Scaling a single fixed block
does not provide coverage of all integer targets.

Local Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Standalone strict compilation, 13 named standard-only axiom reports.
No full root Lake build, priority claim, external submission or solved
status change.
