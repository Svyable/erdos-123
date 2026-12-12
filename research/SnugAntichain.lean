import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith

namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hs : IsSnug ε A) :
    IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hne, hsnug⟩ := hs
  intro a ha b hb hneab hdvd
  have ha' : a ∈ A := ha
  have hb' : b ∈ A := hb
  have hm : (A.min' hne : ℝ) ≤ a := by
    exact_mod_cast Finset.min'_le A a ha'
  have hm0 : 0 ≤ (A.min' hne : ℝ) := by positivity
  have ha_pos : 0 < a := by
    by_contra hn
    have : a = 0 := by omega
    subst a
    have hmin : A.min' hne = 0 := by
      have := Finset.min'_le A 0 ha'
      omega
    simpa [hmin] using hsnug 0 ha'
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · have hbpos := hsnug b hb'
      have hbzero : b = 0 := by simpa using hk
      have hmin : A.min' hne = 0 := by
        have := Finset.min'_le A b hb'
        omega
      simp [hmin, hbzero] at hbpos
    · exact hneab (by simpa using hk.symm)
  have hmul : 2 * a ≤ b := by
    rw [hk, Nat.mul_comm 2 a]
    exact Nat.mul_le_mul_left a hk2
  have hreal : 2 * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmul
  have hupper := hsnug b hb'
  have hcoef : (1 + ε) * (A.min' hne : ℝ) ≤ 2 * (A.min' hne : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hm0
  linarith

#print axioms snug_antichain

end Erdos123
