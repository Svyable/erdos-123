import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hA : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hne, hs⟩ := hA
  intro a ha b hb hab hd
  have ha' : a ∈ A := ha
  have hb' : b ∈ A := hb
  have hm := A.min'_le a ha'
  have hmin := hs (A.min' hne) (A.min'_mem hne)
  have hminpos : 0 < A.min' hne := by
    by_contra! hn
    have hz : A.min' hne = 0 := by omega
    simp [hz] at hmin
  obtain ⟨k, hk⟩ := hd
  have hap : 0 < a := lt_of_lt_of_le hminpos hm
  have hbp : 0 < b := lt_of_lt_of_le hminpos (A.min'_le b hb')
  have hk2 : 2 ≤ k := by
    by_cases h0 : k = 0
    · simp [h0] at hk
      omega
    by_cases h1 : k = 1
    · simp [h1] at hk
      exact False.elim (hab hk.symm)
    omega
  have hmul : 2 * a ≤ b := by
    rw [hk, Nat.mul_comm 2 a]
    exact Nat.mul_le_mul_left a hk2
  have hreal : (2 : ℝ) * a ≤ b := by exact_mod_cast hmul
  have hmreal : (A.min' hne : ℝ) ≤ a := by exact_mod_cast hm
  have hposreal : 0 ≤ (A.min' hne : ℝ) := Nat.cast_nonneg _
  have hbound : (1 + ε) * (A.min' hne : ℝ) ≤ 2 * a := by
    calc
      _ ≤ 2 * (A.min' hne : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hposreal
      _ ≤ _ := by linarith
  linarith [hs b hb']

#print axioms snug_antichain
end Erdos123
