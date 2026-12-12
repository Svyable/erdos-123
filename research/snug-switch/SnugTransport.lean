import ModularSwitch
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

namespace Erdos123.ModularSwitch
open Filter Submonoid
open scoped Pointwise BigOperators

/-- Literal definition from FormalConjectures/ErdosProblems/123.lean.
The namespace is distinct to avoid importing the unsolved comparator. -/
def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

def Snug235 (ε : ℝ) (n : ℕ) : Prop :=
  ∃ A : Finset ℕ, (A : Set ℕ) ⊆ ↑(powers 2) * ↑(powers 3) * ↑(powers 5) ∧
    IsSnug ε A ∧ ∑ x ∈ A, x = n

theorem band_rep_to_snug {num den n : ℕ} (hn : 0<n) (h : BandRep num den n) :
    Snug235 ((num:ℝ)/den) n := by
  obtain ⟨lo,hi,hlo,hd,hr,xs,hnd,hsum,hband,_⟩ := h
  let A := xs.toFinset
  have hA : A.Nonempty := by
    cases xs with
    | nil => simp at hsum; omega
    | cons a as => exact ⟨a,List.mem_toFinset.mpr (by simp)⟩
  have hsum' : ∑ x ∈ A, x=n := by
    dsimp [A]
    have h := List.sum_toFinset id hnd
    simpa using h.trans (by simpa using hsum)
  refine ⟨A,?_,⟨hA,?_⟩,hsum'⟩
  · intro x hx
    have hm : x∈xs := List.mem_toFinset.mp hx
    obtain ⟨a,b,c,rfl⟩ := (hband x hm).2.2
    exact Set.mem_mul.mpr ⟨2^a*3^b,
      Set.mem_mul.mpr ⟨2^a,Submonoid.pow_mem _ (Submonoid.mem_powers 2) a,
        3^b,Submonoid.pow_mem _ (Submonoid.mem_powers 3) b,rfl⟩,
      5^c,Submonoid.pow_mem _ (Submonoid.mem_powers 5) c,rfl⟩
  · intro x hx
    have hm : A.min' hA∈xs := List.mem_toFinset.mp (Finset.min'_mem A hA)
    have hx' : x∈xs := List.mem_toFinset.mp hx
    have hmin := (hband _ hm).1
    have hhi := (hband x hx').2.1
    have hmul : den*x<(den+num)*A.min' hA :=
      lt_of_le_of_lt (Nat.mul_le_mul_left den hhi)
        (lt_of_lt_of_le hr (Nat.mul_le_mul_left (den+num) hmin))
    have hreal : (den:ℝ)*(x:ℝ)<((den:ℝ)+(num:ℝ))*(A.min' hA:ℝ) := by
      exact_mod_cast hmul
    have hd' : (0:ℝ)<den := by exact_mod_cast hd
    have hEq : (1+(num:ℝ)/den)*(A.min' hA:ℝ)=
        (((den:ℝ)+(num:ℝ))*(A.min' hA:ℝ))/den := by
      rw [←div_mul_eq_mul_div,add_div,div_self (ne_of_gt hd')]
    rw [hEq,lt_div_iff₀ hd',mul_comm (x:ℝ)]
    exact hreal

theorem snug_mono {ε δ : ℝ} {n : ℕ} (h : Snug235 ε n) (hle : ε≤δ) :
    Snug235 δ n := by
  obtain ⟨A,hA,⟨hn,h⟩,hs⟩ := h
  refine ⟨A,hA,⟨hn,?_⟩,hs⟩
  intro a ha
  exact lt_of_lt_of_le (h a ha) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Exact rational-band chain suffices for the original all-real-epsilon
snug conjecture, using just the cofinal unit fractions. -/
def UnitBandChains : Prop :=
  ∀ den : ℕ, 0<den → ∃ L U : ℕ→ℕ,
    (∀ n, ∃ j,n≤U j) ∧
    (∀ j,L (j+1)≤U j+1) ∧
    (∀ j n,L j≤n → n≤U j → BandRep 1 den n)

theorem unit_band_chains_suffice (h : UnitBandChains) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, Snug235 ε n := by
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hdpos : 0<d := by
    by_contra! hzero
    have hd0 : d=0 := by omega
    rw [hd0,Nat.cast_zero] at hd
    have : (0:ℝ)<1/ε := one_div_pos.mpr hε
    linarith
  have hsmall : (1:ℝ)/d≤ε := by
    apply le_of_lt
    have hd' : (0:ℝ)<d := by exact_mod_cast hdpos
    apply (div_lt_iff₀ hd').mpr
    have hh := (div_lt_iff₀ hε).mp hd
    simpa [mul_comm] using hh
  obtain ⟨L,U,hcofinal,hjoin,hlocal⟩ := h d hdpos
  apply Filter.eventually_atTop.mpr
  refine ⟨max 1 (L 0),fun n hn => ?_⟩
  have hn1 : 0<n := by omega
  have hb := cofinal_band_rep L U hcofinal hjoin hlocal n (by omega)
  exact snug_mono (band_rep_to_snug hn1 hb) (by simpa using hsmall)

theorem actual_snug_three_quarters :
    ∀ n : ℕ, 93≤n → n≤96 → Snug235 (3/4) n := by
  intro n hn hu
  have h := band_rep_to_snug (by omega : 0<n) (actual_modular_switch_example n hn hu)
  simpa using h

#print axioms band_rep_to_snug
#print axioms snug_mono
#print axioms unit_band_chains_suffice
#print axioms actual_snug_three_quarters
end Erdos123.ModularSwitch
