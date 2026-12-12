/-
  Erdős Problem 123 — Challenge (Palomar-style package).

  Definitions and theorem statements copied from
  `FormalConjectures/ErdosProblems/123.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, fetched live
  2026-12-11), where both are still `sorry`. The main theorem carries
  a `formal_proof` link there to plby/lean-proofs (the ported proof in
  `Solution/Port.lean`); `erdos_123.variants.erdos_lewin_3_5_7` has no
  link. A full Palomar registry scan on 2026-12-11 (2,577 entries)
  found no entry for problem 123. The open snug variant
  `powers_2_3_5_snug` is not claimed.

  Classical results, formalized/ported — not new mathematics.
  `Solution.lean` proves the theorems; it does not import this file
  (Palomar convention: the comparator checks the two agree).
-/
module

public import Mathlib

@[expose] public section

open Filter
open Submonoid
open scoped Pointwise

namespace Erdos123

/--
A sequence is said to be $d$-complete if every large integer is the sum of distinct integers from the
sequence, none of which divide any other. This particular case of $d$-completeness was conjectured by
Erdős and Lewin [ErLe96], who (among other related results) prove this when $a=3$, $b=5$, and $c=7$.
-/
def IsDComplete (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ s : Finset ℕ,
    -- The summands come from A
    (s : Set ℕ) ⊆ A ∧
    -- No summand divides another
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    -- They sum to n
    s.sum id = n

/--
Predicate for pairwise coprimality of three integers.
Requires all three input values to be pairwise coprime to each other.
-/
def PairwiseCoprime (a b c : ℕ) : Prop := Pairwise (Nat.Coprime.onFun ![a, b, c])

theorem erdos_123 : ∀ a > 1, ∀ b > 1, ∀ c > 1, PairwiseCoprime a b c →
    IsDComplete (↑(powers a) * ↑(powers b) * ↑(powers c)) := by sorry

theorem erdos_123.variants.erdos_lewin_3_5_7 :
    IsDComplete (↑(powers 3) * ↑(powers 5) * ↑(powers 7)) := by sorry

end Erdos123
