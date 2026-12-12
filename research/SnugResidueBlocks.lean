import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Pointwise.Set.Basic

namespace Erdos123.ResidueBlocks
open Finset Filter Submonoid
open scoped BigOperators Pointwise

def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

/-- A common window, rather than a separate minimum for each block. -/
def Window (S : Set ℕ) (ε : ℝ) (l : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, a ∈ S ∧ l ≤ a ∧ (a : ℝ) < (1+ε)*(l:ℝ)

def Represents (A : Finset ℕ) (n : ℕ) : Prop :=
  ∃ T : Finset ℕ, T ⊆ A ∧ T.sum id = n

def APBlock (A : Finset ℕ) (base d m : ℕ) : Prop :=
  ∀ i ≤ m, Represents A (base+d*i)

/-- One bounded subset-sum representative for EVERY residue class.
The baseline can be large; only the spread H competes with the AP. -/
def ResidueNet (B : Finset ℕ) (base d H : ℕ) : Prop :=
  ∀ r < d, ∃ v, base ≤ v ∧ v ≤ base+H ∧ v%d=r ∧ Represents B v

theorem rep_union {A B : Finset ℕ} {u v : ℕ} (hd : Disjoint A B)
    (hu : Represents A u) (hv : Represents B v) : Represents (A∪B) (u+v) := by
  obtain ⟨U,hU,hsU⟩ := hu
  obtain ⟨V,hV,hsV⟩ := hv
  have hUV := Finset.disjoint_of_subset_right hV (Finset.disjoint_of_subset_left hU hd)
  refine ⟨U∪V,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_left _ (hU h)
    · exact Finset.mem_union_right _ (hV h)
  · rw [Finset.sum_union hUV,hsU,hsV]

theorem residue_interval {A B : Finset ℕ} {a b d m H n : ℕ}
    (hd : 0<d) (hdis : Disjoint A B)
    (ha : APBlock A a d m) (hb : ResidueNet B b d H)
    (hlo : a+b+H≤n) (hhi : n≤a+b+d*m) :
    Represents (A∪B) n := by
  obtain ⟨v,hvb,hvH,hmod,hv⟩ := hb ((n-a)%d) (Nat.mod_lt _ hd)
  have hvn : v≤n-a := by omega
  have he : Nat.ModEq d (n-a) v := hmod.symm
  have hsub : Nat.ModEq d (n-a-v) 0 := by
    simpa using he.sub hvn (Nat.le_refl v) (Nat.ModEq.refl v)
  have hdiv := Nat.modEq_zero_iff_dvd.mp hsub
  let i := (n-a-v)/d
  have hi : d*i=n-a-v := Nat.mul_div_cancel' hdiv
  have hbound : i≤m := Nat.le_of_mul_le_mul_left (by omega : d*i≤d*m) hd
  have h := rep_union hdis (ha i hbound) hv
  have hn : a+d*i+v=n := by omega
  rwa [hn] at h

theorem window_rep_snug {S : Set ℕ} {ε : ℝ} {l n : ℕ} {A : Finset ℕ}
    (hε : 0<ε) (hn : 0<n) (hw : Window S ε l A)
    (hr : Represents A n) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ IsSnug ε T ∧ T.sum id=n := by
  obtain ⟨T,hT,hsum⟩ := hr
  have hne : T.Nonempty := by
    by_contra! he
    have hz := he
    simp [hz] at hsum
    omega
  refine ⟨T,fun x hx => (hw x (hT hx)).1,⟨hne,?_⟩,hsum⟩
  intro x hx
  have hm := (hw (T.min' hne) (hT (T.min'_mem hne))).2.1
  have hm' : (l:ℝ)≤T.min' hne := by exact_mod_cast hm
  exact lt_of_lt_of_le (hw x (hT hx)).2.2
    (mul_le_mul_of_nonneg_left hm' (by linarith))

theorem snug_residue_interval {S : Set ℕ} {ε : ℝ} {l a b d m H n : ℕ}
    {A B : Finset ℕ}
    (hε : 0<ε) (hn : 0<n) (hd : 0<d) (hdis : Disjoint A B)
    (hw : Window S ε l (A∪B)) (ha : APBlock A a d m)
    (hb : ResidueNet B b d H)
    (hlo : a+b+H≤n) (hhi : n≤a+b+d*m) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ IsSnug ε T ∧ T.sum id=n :=
  window_rep_snug hε hn hw (residue_interval hd hdis ha hb hlo hhi)

/-- Exact bounded two-coin transport. No unbounded coefficient is
silently used as a subset multiplicity. -/
theorem bounded_coprime_coefficients {d e I J n : ℕ}
    (hd : 0<d) (he : 0<e) (hc : d.Coprime e)
    (hj : d-1≤J) (hl : e*(d-1)≤n) (hu : n≤d*I) :
    ∃ i≤I, ∃ j≤J, d*i+e*j=n := by
  let z := Nat.chineseRemainder hc n 0
  have hz := Nat.chineseRemainder_lt_mul hc n 0 (by omega : d≠0) (by omega : e≠0)
  have hze : e∣z.val := Nat.modEq_zero_iff_dvd.mp z.property.2
  let j := z.val/e
  have hjval : e*j=z.val := Nat.mul_div_cancel' hze
  have hjd : j<d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=e)
    rw [hjval,Nat.mul_comm e d]
    exact hz
  have hjle : j≤d-1 := by omega
  have hzle : z.val≤n := by
    rw [← hjval]
    exact (Nat.mul_le_mul_left e hjle).trans hl
  have hsub : Nat.ModEq d (n-z.val) 0 :=
    by simpa using z.property.1.symm.sub hzle (Nat.le_refl z.val) (Nat.ModEq.refl _)
  let i := (n-z.val)/d
  have hival : d*i=n-z.val := Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp hsub)
  exact ⟨i,Nat.le_of_mul_le_mul_left (by omega) hd,j,by omega,by omega⟩

theorem ap_pair_interval {A B : Finset ℕ} {a b d e I J n : ℕ}
    (hd : 0<d) (he : 0<e) (hc : d.Coprime e) (hdis : Disjoint A B)
    (ha : APBlock A a d I) (hb : APBlock B b e J)
    (hj : d-1≤J) (hlo : a+b+e*(d-1)≤n) (hhi : n≤a+b+d*I) :
    Represents (A∪B) n := by
  obtain ⟨i,hi,j,hj',hij⟩ := bounded_coprime_coefficients hd he hc hj
    (by omega : e*(d-1)≤n-a-b) (by omega : n-a-b≤d*I)
  have h := rep_union hdis (ha i hi) (hb j hj')
  have hn : (a+d*i)+(b+e*j)=n := by omega
  rwa [hn] at h

/-- Sharp lower conductor for a bounded AP coefficient, proved by CRT:
the congruence forbids a positive overshoot smaller than d. -/
theorem bounded_coprime_lower {d e I J n : ℕ}
    (hd : 0<d) (he : 0<e) (hc : d.Coprime e)
    (hj : d-1≤J) (hl : (d-1)*(e-1)≤n) (hu : n≤d*I) :
    ∃ i≤I, ∃ j≤J, d*i+e*j=n := by
  let z := Nat.chineseRemainder hc n 0
  have hz := Nat.chineseRemainder_lt_mul hc n 0 (by omega : d≠0) (by omega : e≠0)
  have hze : e∣z.val := Nat.modEq_zero_iff_dvd.mp z.property.2
  let j := z.val/e
  have hjval : e*j=z.val := Nat.mul_div_cancel' hze
  have hjd : j<d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=e)
    rw [hjval,Nat.mul_comm e d]
    exact hz
  have hjle : j≤d-1 := by omega
  have hprod : z.val≤e*(d-1) := by
    rw [← hjval]
    exact Nat.mul_le_mul_left e hjle
  have hidentity : e*(d-1)=(d-1)*(e-1)+(d-1) := by
    have h := Nat.mul_add (d-1) (e-1) 1
    rw [show e-1+1=e by omega,Nat.mul_one,Nat.mul_comm (d-1) e] at h
    exact h
  have hzle : z.val≤n := by
    by_contra! hh
    have hmod : Nat.ModEq d (z.val-n) 0 := by
      simpa using z.property.1.sub hh.le (Nat.le_refl n) (Nat.ModEq.refl n)
    have hgap := Nat.le_of_dvd (by omega : 0<z.val-n) (Nat.modEq_zero_iff_dvd.mp hmod)
    omega
  have hsub : Nat.ModEq d (n-z.val) 0 := by
    simpa using z.property.1.symm.sub hzle (Nat.le_refl z.val) (Nat.ModEq.refl _)
  let i := (n-z.val)/d
  have hival : d*i=n-z.val := Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp hsub)
  exact ⟨i,Nat.le_of_mul_le_mul_left (by omega) hd,j,by omega,by omega⟩

/-- Reflection of the bounded coefficient box extends the interval
to the opposite conductor. No repetition beyond the given bounds. -/
theorem bounded_coprime_center {d e I J n : ℕ}
    (hd : 0<d) (he : 0<e) (hc : d.Coprime e)
    (hi : e-1≤I) (hj : d-1≤J)
    (hl : (d-1)*(e-1)≤n)
    (hu : n+(d-1)*(e-1)≤d*I+e*J) :
    ∃ i≤I, ∃ j≤J, d*i+e*j=n := by
  by_cases hn : n≤d*I
  · exact bounded_coprime_lower hd he hc hj hl hn
  by_cases hm : n≤e*J
  · obtain ⟨j,hj',i,hi',hs⟩ := bounded_coprime_lower he hd hc.symm hi
      (by simpa [Nat.mul_comm] using hl) hm
    exact ⟨i,hi',j,hj',by omega⟩
  let t := d*I+e*J-n
  have ht : (d-1)*(e-1)≤t := by omega
  have ht' : t≤d*I := by omega
  obtain ⟨i,hi',j,hj',hs⟩ := bounded_coprime_lower hd he hc hj ht ht'
  refine ⟨I-i,by omega,J-j,by omega,?_⟩
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  have hdi := Nat.mul_le_mul_left d hi'
  have hej := Nat.mul_le_mul_left e hj'
  omega

theorem ap_pair_center {A B : Finset ℕ} {a b d e I J n : ℕ}
    (hd : 0<d) (he : 0<e) (hc : d.Coprime e) (hdis : Disjoint A B)
    (ha : APBlock A a d I) (hb : APBlock B b e J)
    (hi : e-1≤I) (hj : d-1≤J)
    (hlo : a+b+(d-1)*(e-1)≤n)
    (hhi : n+(d-1)*(e-1)≤a+b+d*I+e*J) :
    Represents (A∪B) n := by
  obtain ⟨i,hi',j,hj',hs⟩ := bounded_coprime_center hd he hc hi hj
    (by omega : (d-1)*(e-1)≤n-a-b)
    (by omega : n-a-b+(d-1)*(e-1)≤d*I+e*J)
  have h := rep_union hdis (ha i hi') (hb j hj')
  have hn : (a+d*i)+(b+e*j)=n := by omega
  rwa [hn] at h

/-- An interval ladder is a sufficient certificate for eventual coverage.
The windows and the two carriers may change at every rung. -/
structure Rung (S : Set ℕ) (ε : ℝ) where
  A : Finset ℕ
  B : Finset ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  d : ℕ
  m : ℕ
  H : ℕ
  dpos : 0<d
  disjoint : Disjoint A B
  window : Window S ε l (A∪B)
  ap : APBlock A a d m
  net : ResidueNet B b d H

def Rung.lower {S : Set ℕ} {ε : ℝ} (r : Rung S ε) := r.a+r.b+r.H
def Rung.upper {S : Set ℕ} {ε : ℝ} (r : Rung S ε) := r.a+r.b+r.d*r.m

theorem ladder_cover {S : Set ℕ} {ε : ℝ} (hε : 0<ε)
    (r : ℕ → Rung S ε)
    (hpos : 0<(r 0).lower)
    (hjoin : ∀ j, (r (j+1)).lower≤(r j).upper+1)
    (hcofinal : ∀ n, ∃ j, n≤(r j).upper) :
    ∀ᶠ n : ℕ in atTop, ∃ T : Finset ℕ,
      (T : Set ℕ) ⊆ S ∧ IsSnug ε T ∧ T.sum id=n := by
  rw [Filter.eventually_atTop]
  refine ⟨(r 0).lower,?_⟩
  intro n hn
  have hnpos : 0<n := by omega
  obtain ⟨j,hj⟩ := hcofinal n
  have hcover : ∀ j, n≤(r j).upper → ∃ k, (r k).lower≤n ∧ n≤(r k).upper := by
    intro j
    induction j with
    | zero => exact fun h => ⟨0,hn,h⟩
    | succ j ih =>
      intro h
      by_cases hl : (r (j+1)).lower≤n
      · exact ⟨j+1,hl,h⟩
      · have hlink := hjoin j
        exact ih (by omega)
  obtain ⟨k,hlo,hhi⟩ := hcover j hj
  exact snug_residue_interval hε hnpos (r k).dpos (r k).disjoint
    (r k).window (r k).ap (r k).net hlo hhi

def Smooth235 : Set ℕ := {x | ∃ i j k : ℕ, x=2^i*3^j*5^k}

theorem smooth235_eq : Smooth235 =
    (↑(powers (2:ℕ)) * ↑(powers (3:ℕ)) * ↑(powers (5:ℕ)) : Set ℕ) := by
  ext x
  constructor
  · rintro ⟨i,j,k,rfl⟩
    exact Set.mul_mem_mul
      (Set.mul_mem_mul (Submonoid.pow_mem _ (Submonoid.mem_powers 2) i)
        (Submonoid.pow_mem _ (Submonoid.mem_powers 3) j))
      (Submonoid.pow_mem _ (Submonoid.mem_powers 5) k)
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨s,hs,t,ht,rfl⟩ := Set.mem_mul.mp hu
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp ht
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp hv
    exact ⟨i,j,k,by rw [←hi,←hj,←hk]⟩

def fixtureA : Finset ℕ := {48,50,60,64}
def fixtureB : Finset ℕ := {54,72,75}

theorem fixture_ap : APBlock fixtureA 108 2 3 := by
  intro i hi
  interval_cases i
  · exact ⟨{48,60},by decide,by decide⟩
  · exact ⟨{50,60},by decide,by decide⟩
  · exact ⟨{48,64},by decide,by decide⟩
  · exact ⟨{50,64},by decide,by decide⟩

theorem fixture_net : ResidueNet fixtureB 126 2 3 := by
  intro r hr
  interval_cases r
  · exact ⟨126,by decide,by decide,by decide,⟨{54,72},by decide,by decide⟩⟩
  · exact ⟨129,by decide,by decide,by decide,⟨{54,75},by decide,by decide⟩⟩

theorem fixture_window : Window Smooth235 (3/5) 48 (fixtureA∪fixtureB) := by
  intro a ha
  have h : a=48 ∨ a=50 ∨ a=60 ∨ a=64 ∨ a=54 ∨ a=72 ∨ a=75 := by
    have hh : a=54 ∨ a=72 ∨ a=48 ∨ a=50 ∨ a=60 ∨ a=64 ∨ a=75 := by simpa [fixtureA,fixtureB] using ha
    rcases hh with h|h|h|h|h|h|h <;> simp [h]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨4,1,0,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨1,0,2,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨2,1,1,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨6,0,0,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨1,3,0,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨3,2,0,by decide⟩,by decide,by norm_num⟩
  · exact ⟨⟨0,1,2,by decide⟩,by decide,by norm_num⟩

theorem fixture_snug (n : ℕ) (hl : 237≤n) (hu : n≤240) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ Smooth235 ∧ IsSnug (3/5) T ∧ T.sum id=n := by
  exact snug_residue_interval (by norm_num) (by omega) (by decide)
    (by decide) fixture_window fixture_ap fixture_net hl hu

theorem fixture_apB : APBlock fixtureB 126 3 1 := by
  intro i hi
  interval_cases i
  · exact ⟨{54,72},by decide,by decide⟩
  · exact ⟨{54,75},by decide,by decide⟩

theorem fixture_center (n : ℕ) (hl : 236≤n) (hu : n≤241) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ Smooth235 ∧ IsSnug (3/5) T ∧ T.sum id=n := by
  apply window_rep_snug (by norm_num : (0:ℝ)<3/5) (by omega) fixture_window
  exact ap_pair_center (by decide) (by decide) (by decide) (by decide)
    fixture_ap fixture_apB (by decide) (by decide) (by omega) (by omega)

/-- Common gcd is an actual obstruction to residue completion. -/
theorem common_divisor_blocks_net {B : Finset ℕ} {g b d H : ℕ}
    (hg : 1<g) (hdpos : 0<d) (hgd : g∣d) (hB : ∀ x∈B, g∣x) :
    ¬ ResidueNet B b d H := by
  intro hn
  have hd : g≤d := Nat.le_of_dvd hdpos hgd
  obtain ⟨v,_,_,hv,⟨T,hT,hs⟩⟩ := hn 1 (by omega)
  have hdiv : g∣v := by
    rw [←hs]
    have hsum : ∀ U : Finset ℕ, U⊆B → g∣U.sum id := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert x U hnot ih =>
        intro hsub
        rw [Finset.sum_insert hnot]
        exact dvd_add (hB x (hsub (by simp))) (ih (fun y hy => hsub (by simp [hy])))
    exact hsum T hT
  have hdiv' : g∣v%d := by
    have h := Nat.div_add_mod v d
    have hmul : g∣d*(v/d) := dvd_mul_of_dvd_left hgd _
    have hsub := Nat.dvd_sub hdiv hmul
    have he : v-d*(v/d)=v%d := by omega
    rwa [he] at hsub
  rw [hv] at hdiv'
  have hle := Nat.le_of_dvd (by decide : 0<1) hdiv'
  omega

#print axioms rep_union
#print axioms residue_interval
#print axioms snug_residue_interval
#print axioms bounded_coprime_coefficients
#print axioms ap_pair_interval
#print axioms bounded_coprime_lower
#print axioms bounded_coprime_center
#print axioms ap_pair_center
#print axioms ladder_cover
#print axioms smooth235_eq
#print axioms fixture_snug
#print axioms fixture_center
#print axioms common_divisor_blocks_net
end Erdos123.ResidueBlocks
