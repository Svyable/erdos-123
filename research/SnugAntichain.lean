import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Tactic

set_option warningAsError true
namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hA : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hne, hs⟩ := hA
  have hmin := hs _ (Finset.min'_mem A hne)
  have hminpos : 0 < A.min' hne := by
    by_contra! h
    have he : A.min' hne = 0 := by omega
    simp [he] at hmin
  intro a ha b hb hab hd
  have hamin := Finset.min'_le A a ha
  have hbmin := Finset.min'_le A b hb
  have ha0 : 0 < a := hminpos.trans_le hamin
  have hb0 : 0 < b := hminpos.trans_le hbmin
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hba : 2 * a ≤ b := by
    rw [hk, mul_comm 2 a]
    exact Nat.mul_le_mul_left a hk2
  have hbound := hs b hb
  have hm : (0 : ℝ) ≤ A.min' hne := by positivity
  have h1 : (1 + ε) * (A.min' hne : ℝ) ≤ 2 * (A.min' hne : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hm
  have h2 : (A.min' hne : ℝ) ≤ a := by exact_mod_cast hamin
  have h3 : (2 : ℝ) * a ≤ b := by exact_mod_cast hba
  linarith

#print axioms snug_antichain
end Erdos123
