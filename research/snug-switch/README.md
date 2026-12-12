# Modular switch chains for the open 2,3,5-snug variant

New attack interface, not a resolution. Base 6bd1b8aa0acb27c2ecc3c45ddb2689f49fe1e0eb.
The main d-completeness theorem is already solved; this targets the stronger
open powers_2_3_5_snug variant in FormalConjectures/ErdosProblems/123.lean.
SnugTransport copies the exact IsSnug predicate and expresses the literal
existential over Finset, powers of 2,3,5, strict multiplicative ratio and sum,
in a separate namespace. No comparator import or proof status transfer.

A switch is a pair (u,v), u<=v, with positive smooth endpoints in one narrow
band. The support of all switches must be duplicate-free. Selecting one from
each pair realizes base + a subset sum of differences. It gives distinct
summands of exactly the prescribed cardinality; difference repetitions are
allowed because support disjointness, not difference uniqueness, is required.

Separate the switch list into A (residue reservoir) and B (progression).
For m>0 suppose every residue modulo m has an A-difference subset sum in
[L,U]. Suppose B realizes each multiple mk for 0<=k<=K. For every
U<=n<=L+mK, choose a reservoir representative a congruent to n. Then
0<=n-a<=mK and m divides n-a; fill it using the progression.
This proves a full interval without a unit switch difference.

The progression premise can be certified using a complete-sequence
recurrence on the divided differences and the scaled_subset lemma.
The snug-band width condition is exact integer arithmetic:
den*hi < (den+num)*lo, 0<den and lo>0. For num<=den the distinct
summands form a divisibility antichain. The real adapter proves actual
IsSnug (num/den) for nonzero totals, and transports the smooth product
membership to the original power-submonoid expression.

Concrete kernel example, all differences >1:
A=[(24,27)], B=[(30,32),(36,40)].
Differences are 3,2,4; m=2, L=0, U=3, K=3; base=90.
Thus every total 93..96 is represented by three distinct 2,3,5-smooth
integers in [24,40], with strict snugness epsilon=3/4.
The positive band is genuinely narrower than a factor of two.

The new UnitBandChains proposition asks, for every positive integer den,
for a chain of certified local rational-width 1/den representation
intervals [L_j,U_j] with cofinal upper endpoints and L_(j+1)<=U_j+1.
No monotonicity is assumed beyond the stated overlap and cofinality.
Strong induction on a witnessing index proves all n>=L_0 are covered.
The Archimedean unit fraction argument and Snug235 monotonicity then prove
unit_band_chains_suffice, the original all-real-epsilon eventual conjecture.
It is a sufficient condition, not an equivalence. Arbitrarily large smooth
switch families meeting the progression/residue and overlap hypotheses
remain to be constructed. A finite example or dense collection of isolated
intervals is insufficient.

The arithmetic glue and overlapping interval lemma are elementary; no
mathematical priority claim. The new attack is the joint construction
interface for the open snug variant, not a claimed new classical theorem.

Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Two modules compiled with warnings fatal, exit0, 15 named standard-only
axiom reports (11+4); no proof admissions, custom axioms or native_decide.
No full repository Lake build, merge, independent referee review, or
external submission. Reproduce from a prepared pinned Mathlib checkout:
SNUG_MATHLIB=/absolute/path/to/mathlib bash research/snug-switch/replay.sh
