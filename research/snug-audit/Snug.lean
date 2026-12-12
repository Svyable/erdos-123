/-
Independent standalone proof of the exact snug-antichain lemma.
Checked with Lean 4.35.0-rc2 and mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55:
lean -DwarningAsError=true Snug.lean
Exit 0; [propext, Classical.choice, Quot.sound].
This is a separate audit module, not a duplicate declaration imported by Solution.
Repository-pinned Lean 4.28.0 build of PR #2 is a separate obligation.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Antichain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos123

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, (a : ℝ) < (1 + ε) * A.min' hA

theorem snug_antichain {ε : ℝ} {A : Finset ℕ}
    (hε : ε ≤ 1) (hA : IsSnug ε A) : IsAntichain (· ∣ ·) (A : Set ℕ) := by
  obtain ⟨hne, hs⟩ := hA
  have hm : 0 < A.min' hne := by
    by_contra! h
    have hz : A.min' hne = 0 := by omega
    have hh := hs _ (Finset.min'_mem A hne)
    rw [hz] at hh
    simp at hh
  intro a ha b hb hab hd
  have ha' : a ∈ A := ha
  have hb' : b ∈ A := hb
  have hma := Finset.min'_le A a ha'
  have hap : 0 < a := lt_of_lt_of_le hm hma
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hh : k = 0 ∨ k = 1 := by omega
    rcases hh with rfl | rfl
    · simp at hk
      have hmb := Finset.min'_le A b hb'
      omega
    · simp at hk
      exact hab hk.symm
  have htwo : 2 * a ≤ b := by
    rw [hk, Nat.mul_comm 2 a]
    exact Nat.mul_le_mul_left a hk2
  have hbound := hs b hb'
  have hmin_nonneg : (0 : ℝ) ≤ A.min' hne := by positivity
  have hupper : (1 + ε) * (A.min' hne : ℝ) ≤ 2 * (A.min' hne : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hmin_nonneg
  have hmaR : (A.min' hne : ℝ) ≤ a := by exact_mod_cast hma
  have htwoR : 2 * (a : ℝ) ≤ b := by exact_mod_cast htwo
  linarith

#print axioms snug_antichain
end Erdos123
