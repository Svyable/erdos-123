import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain

namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hs : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hA, h⟩ := hs
  have hm := h _ (Finset.min'_mem A hA)
  have hpos : 0 < A.min' hA := by
    by_cases hz : A.min' hA = 0
    · simp [hz] at hm
    · exact Nat.pos_of_ne_zero hz
  intro a ha b hb hab hd
  have ha' : a ∈ A := ha
  have hb' : b ∈ A := hb
  obtain ⟨k, hk⟩ := hd
  have ham := Finset.min'_le A a ha'
  have hbm := Finset.min'_le A b hb'
  have hk2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · simp [hk0] at hk
      omega
    · by_cases hk1 : k = 1
      · simp [hk1] at hk
        exact False.elim (hab hk.symm)
      · omega
  have hmul : 2 * A.min' hA ≤ b := by
    rw [hk, mul_comm 2 (A.min' hA)]
    exact Nat.mul_le_mul ham hk2
  have htwo : (1 + ε : ℝ) ≤ 2 := by
    simpa [add_comm, one_add_one_eq_two] using add_le_add_left hε 1
  have hupper : (b : ℝ) < 2 * (A.min' hA : ℝ) :=
    (h b hb').trans_le (mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg _))
  have hlower : 2 * (A.min' hA : ℝ) ≤ b := by
    exact_mod_cast hmul
  exact (not_lt_of_ge hlower) hupper

#print axioms snug_antichain
end Erdos123
