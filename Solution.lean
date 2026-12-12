/-
  Erdős Problem 123 — Solution.

  Proves, with definitions and statements identical to `Challenge.lean`
  / formal-conjectures `FormalConjectures/ErdosProblems/123.lean`
  (main 9c07ad10, fetched 2026-12-11):

  * `erdos_123` — for pairwise coprime `a, b, c > 1`, the set
    `{a^k b^l c^m}` is d-complete (resolved affirmatively by GPT 5.6
    prompted by Snyder, per formal-conjectures; Lean formalization by
    Alexeev / Star Fleet Math et al., ported in `Solution/Port.lean`
    with attribution under namespace `Erdos123Port`);
  * `erdos_123.variants.erdos_lewin_3_5_7` — the `3, 5, 7` case
    (Erdős–Lewin [ErLe96]; corollary of the main theorem, unlinked
    `sorry` in formal-conjectures).

  Bridge (the new step here): the ported `IsDComplete` is
  `∃ N, ∀ n ≥ N, ∃ s, (∀ x ∈ s, x ∈ A) ∧ IsPrimitive s ∧ s.sum id = n`
  and the fc one is the same with `∀ᶠ n in atTop`, `(s : Set ℕ) ⊆ A`,
  and `IsAntichain (· ∣ ·) ↑s`; these are equivalent
  (`Filter.eventually_atTop`, subset = pointwise membership,
  `IsPrimitive` unfolds to the antichain condition). Also
  `Smooth3 a b c = ↑(powers a) * ↑(powers b) * ↑(powers c)` and fc
  `PairwiseCoprime` implies the ported `PairwiseCoprime3`.

  Classical formalization/port plus corollary — not new mathematics,
  no novel resolution claimed. The open snug variant is not claimed.
  No Palomar entry for 123 existed in the full registry scan of
  2026-12-11 (2,577 entries).
-/
module

public import Solution.Port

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

/-- The fc and ported `IsDComplete` definitions agree. -/
theorem isDComplete_iff (A : Set ℕ) :
    IsDComplete A ↔ Erdos123Port.IsDComplete A := by
  unfold IsDComplete Erdos123Port.IsDComplete
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨s, hsA, hanti, hsum⟩ := hN n hn
    exact ⟨s, fun x hx => hsA (Finset.mem_coe.mpr hx), hanti, hsum⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨s, hsA, hprim, hsum⟩ := hN n hn
    refine ⟨s, fun x hx => hsA x (Finset.mem_coe.mp hx), ?_, hsum⟩
    intro x hx y hy hxy
    exact hprim (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hxy

/-- The ported `Smooth3` is the fc product of power submonoids. -/
theorem smooth3_eq (a b c : ℕ) :
    Erdos123Port.Smooth3 a b c = ↑(powers a) * ↑(powers b) * ↑(powers c) := by
  ext x
  constructor
  · rintro ⟨k, l, m, rfl⟩
    apply Set.mul_mem_mul _ (Submonoid.pow_mem _ (Submonoid.mem_powers c) m)
    exact Set.mul_mem_mul (Submonoid.pow_mem _ (Submonoid.mem_powers a) k)
      (Submonoid.pow_mem _ (Submonoid.mem_powers b) l)
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨u', hu', w, hw, rfl⟩ := Set.mem_mul.mp hu
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp hu'
    obtain ⟨l, hl⟩ := (Submonoid.mem_powers_iff _ _).mp hw
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hv
    exact ⟨k, l, m, by rw [← hk, ← hl, ← hm]⟩

/-- fc `PairwiseCoprime` implies the ported `PairwiseCoprime3`. -/
theorem pairwiseCoprime3_of (a b c : ℕ) (h : PairwiseCoprime a b c) :
    Erdos123Port.PairwiseCoprime3 a b c := by
  refine ⟨?_, ?_, ?_⟩
  · have := h (show (0 : Fin 3) ≠ 1 by decide)
    simpa [PairwiseCoprime, Function.onFun] using this
  · have := h (show (0 : Fin 3) ≠ 2 by decide)
    simpa [PairwiseCoprime, Function.onFun] using this
  · have := h (show (1 : Fin 3) ≠ 2 by decide)
    simpa [PairwiseCoprime, Function.onFun] using this

theorem erdos_123 : ∀ a > 1, ∀ b > 1, ∀ c > 1, PairwiseCoprime a b c →
    IsDComplete (↑(powers a) * ↑(powers b) * ↑(powers c)) := by
  intro a ha b hb c hc hcop
  rw [← smooth3_eq a b c, isDComplete_iff]
  exact Erdos123Port.erdos_123 a b c ha hb hc (pairwiseCoprime3_of a b c hcop)

theorem erdos_123.variants.erdos_lewin_3_5_7 :
    IsDComplete (↑(powers 3) * ↑(powers 5) * ↑(powers 7)) := by
  apply erdos_123 3 (by norm_num) 5 (by norm_num) 7 (by norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [Function.onFun, Nat.Coprime] <;> norm_num [Nat.Coprime]

end Erdos123

#print axioms Erdos123.erdos_123
#print axioms Erdos123.erdos_123.variants.erdos_lewin_3_5_7


namespace Erdos123

/-- Exact FormalConjectures definition, 9c07ad10. -/
def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hs : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hA, hsnug⟩ := hs
  intro x hx y hy hxy hd
  have hxA : x ∈ A := Finset.mem_coe.mp hx
  have hyA : y ∈ A := Finset.mem_coe.mp hy
  have hxmin : A.min' hA ≤ x := Finset.min'_le A x hxA
  have hymin : A.min' hA ≤ y := Finset.min'_le A y hyA
  have hypos : 0 < y := by
    by_contra h
    have hy0 : y = 0 := by omega
    have hm0 : A.min' hA = 0 := by omega
    have hh := hsnug y hyA
    rw [hy0, hm0] at hh
    norm_num at hh
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp at hk
      omega
    · exact hxy (by simpa using hk.symm)
  have hlow : 2 * x ≤ y := by
    rw [hk, Nat.mul_comm 2 x]
    exact Nat.mul_le_mul_left x hk2
  have hu := hsnug y hyA
  have hm : (A.min' hA : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxmin
  have hmul : (1 + ε) * (A.min' hA : ℝ) ≤ 2 * (A.min' hA : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hl : 2 * (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hlow
  linarith

end Erdos123

#print axioms Erdos123.snug_antichain
