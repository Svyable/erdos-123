import Init

namespace Erdos123.ModularSwitch

/-- One summand is selected from each disjoint two-point block. -/
structure Switch where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def support : List Switch → List Nat
  | [] => []
  | s::ss => s.lo::s.hi::support ss

def base : List Switch → Nat
  | [] => 0
  | s::ss => s.lo+base ss

def deltas (ss : List Switch) : List Nat :=
  ss.map (fun s => s.hi-s.lo)

def subsetSums : List Nat → List Nat
  | [] => [0]
  | d::ds => subsetSums ds ++ (subsetSums ds).map (fun x => d+x)

theorem subset_append {A B : List Nat} {x y : Nat}
    (hx : x∈subsetSums A) (hy : y∈subsetSums B) :
    x+y∈subsetSums (A++B) := by
  induction A generalizing x with
  | nil =>
    have he : x=0 := by simpa [subsetSums] using hx
    simpa [he] using hy
  | cons d ds ih =>
    change x∈subsetSums ds++(subsetSums ds).map (fun z => d+z) at hx
    rcases List.mem_append.mp hx with h|h
    · exact List.mem_append.mpr (Or.inl (ih h))
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨z+y,ih hz,by omega⟩

theorem support_append (A B : List Switch) : support (A++B)=support A++support B := by
  induction A with
  | nil => rfl
  | cons a as ih => simp [support,ih]

theorem base_append (A B : List Switch) : base (A++B)=base A+base B := by
  induction A with
  | nil => simp [base]
  | cons a as ih => simp [base,ih,Nat.add_assoc]

/-- Realization of a delta subset-sum by exactly one choice from each
switch. Distinctness follows from disjoint support, not from deltas. -/
theorem realize {ss : List Switch} {t : Nat}
    (hvalid : ∀ s∈ss, s.lo≤s.hi)
    (hnd : (support ss).Nodup)
    (ht : t∈subsetSums (deltas ss)) :
    ∃ xs : List Nat, xs.Nodup ∧ xs.length=ss.length ∧
      (∀ x∈xs,x∈support ss) ∧ xs.sum=base ss+t := by
  induction ss generalizing t with
  | nil =>
    have he : t=0 := by simpa [deltas,subsetSums] using ht
    exact ⟨[],List.nodup_nil,rfl,by simp,by simp [base,he]⟩
  | cons s ss ih =>
    have hh := hvalid s (by simp)
    have hn := List.nodup_cons.mp hnd
    have hn' := List.nodup_cons.mp hn.2
    have htail : ∀ s∈ss,s.lo≤s.hi := fun u hu => hvalid u (by simp [hu])
    change t∈subsetSums (deltas ss) ++
      (subsetSums (deltas ss)).map (fun x => (s.hi-s.lo)+x) at ht
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨xs,hx,hlen,hmem,hsum⟩ := ih htail hn'.2 ht
      refine ⟨s.lo::xs,List.nodup_cons.mpr ⟨?_,hx⟩,by simp [hlen],?_,?_⟩
      · intro h
        exact hn.1 (List.mem_cons.mpr (Or.inr (hmem _ h)))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · simp [support]
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (hmem _ hx))))
      · simp only [base,List.sum_cons,hsum]
        omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨xs,hx,hlen,hmem,hsum⟩ := ih htail hn'.2 hu
      refine ⟨s.hi::xs,List.nodup_cons.mpr ⟨?_,hx⟩,by simp [hlen],?_,?_⟩
      · intro h
        exact hn'.1 (hmem _ h)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · simp [support]
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (hmem _ hx))))
      · simp only [base,List.sum_cons,hsum]
        omega

/-- A residue reservoir plus a complete progression covers a genuine
interval, even if no individual switch difference is one. -/
theorem modular_glue {A B : List Nat} {m L U K n : Nat}
    (hm : 0<m)
    (hres : ∀ r, r<m → ∃ a∈subsetSums A,L≤a ∧ a≤U ∧ a%m=r)
    (hprog : ∀ k, k≤K → m*k∈subsetSums B)
    (hlo : U≤n) (hhi : n≤L+m*K) :
    n∈subsetSums (A++B) := by
  obtain ⟨a,ha,haL,haU,hmod⟩ := hres (n%m) (Nat.mod_lt n hm)
  have hn := Nat.mod_add_div n m
  have hb := Nat.mod_add_div a m
  have hdiff : n-a=m*(n/m-a/m) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hk : n/m-a/m≤K := by
    have hle : m*(n/m-a/m)≤m*K := by omega
    exact Nat.le_of_mul_le_mul_left hle hm
  have h := subset_append ha (hprog (n/m-a/m) hk)
  rwa [←hdiff,show a+(n-a)=n by omega] at h

/-- Standard complete-sequence recurrence for a progression in
scaled integer units. Unlike the residue reservoir, this part
may consist entirely of multiples of m. -/
def CompletePrefix : List Nat → Nat → Prop
  | [], K => K=0
  | d::ds, K => ∃ T, CompletePrefix ds T ∧ d≤T+1 ∧ K=T+d

theorem complete_subset {ds : List Nat} {K : Nat}
    (h : CompletePrefix ds K) :
    ∀ k, k≤K → k∈subsetSums ds := by
  induction ds generalizing K with
  | nil =>
    intro k hk
    have he : K=0 := h
    have hk0 : k=0 := by omega
    simp [subsetSums,hk0]
  | cons d ds ih =>
    obtain ⟨T,hT,hd,hK⟩ := h
    intro k hk
    by_cases hle : k≤T
    · exact List.mem_append.mpr (Or.inl (ih hT k hle))
    · have hsmall : k-d≤T := by omega
      have hd' : d≤k := by omega
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨k-d,ih hT _ hsmall,by omega⟩

theorem scaled_subset {ds : List Nat} {k : Nat} (m : Nat)
    (h : k∈subsetSums ds) : m*k∈subsetSums (ds.map (fun d => m*d)) := by
  induction ds generalizing k with
  | nil =>
    have he : k=0 := by simpa [subsetSums] using h
    simp [he,subsetSums]
  | cons d ds ih =>
    change k∈subsetSums ds++(subsetSums ds).map (fun x => d+x) at h
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (Or.inl (ih h))
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨m*z,ih hz,by rw [Nat.mul_add]⟩

def Smooth235 (x : Nat) : Prop :=
  ∃ a b c : Nat,x=2^a*3^b*5^c

/-- A rational snug-band witness, with no real-number approximation:
all elements lie in [lo,hi], where den*hi < (den+num)*lo. -/
def BandRep (num den n : Nat) : Prop :=
  ∃ lo hi : Nat, 0<lo ∧ 0<den ∧ den*hi<(den+num)*lo ∧
    ∃ xs : List Nat, xs.Nodup ∧ xs.sum=n ∧
      (∀ x∈xs,lo≤x ∧ x≤hi ∧ Smooth235 x) ∧
      ∀ a∈xs,∀ b∈xs,a≠b → ¬a∣b

theorem band_antichain {lo hi a b : Nat}
    (_hl : 0<lo) (hr : hi<2*lo) (ha : lo≤a)
    (hb : lo≤b) (hbh : b≤hi) (hne : a≠b) : ¬a∣b := by
  rintro ⟨k,hk⟩
  have hk2 : 2≤k := by
    by_cases h0 : k=0
    · simp [h0] at hk
      omega
    · by_cases h1 : k=1
      · simp [h1] at hk
        omega
      · omega
  have h1 := Nat.mul_le_mul_left a hk2
  have h2 := Nat.mul_le_mul_left 2 ha
  rw [Nat.mul_comm a 2] at h1
  omega

theorem narrow_ratio {num den lo hi : Nat} (_hd : 0<den)
    (hn : num≤den) (hr : den*hi<(den+num)*lo) : hi<2*lo := by
  have h1 := Nat.mul_le_mul_right lo (show den+num≤2*den by omega)
  have h2 : (2*den)*lo=den*(2*lo) := by ac_rfl
  rw [h2] at h1
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hr h1)

/-- The bridge from a residue reservoir and an arithmetic progression
to genuine snug, distinct smooth summands of every total in one band. -/
theorem snug_switch_interval {num den lo hi m L U K : Nat}
    (hd : 0<den) (hn : num≤den) (hlo : 0<lo)
    (hr : den*hi<(den+num)*lo) (hm : 0<m)
    (A B : List Switch)
    (hvalid : ∀ s∈A++B,s.lo≤s.hi)
    (hnd : (support (A++B)).Nodup)
    (hsmooth : ∀ x∈support (A++B),lo≤x ∧ x≤hi ∧ Smooth235 x)
    (hres : ∀ r, r<m → ∃ a∈subsetSums (deltas A),L≤a ∧ a≤U ∧ a%m=r)
    (hprog : ∀ k, k≤K → m*k∈subsetSums (deltas B)) :
    ∀ n, base (A++B)+U≤n → n≤base (A++B)+L+m*K →
      BandRep num den n := by
  intro n hnlo hnhi
  have ht : n-base (A++B)∈subsetSums (deltas A++deltas B) :=
    modular_glue hm hres hprog (by omega) (by omega)
  have ht' : n-base (A++B)∈subsetSums (deltas (A++B)) := by
    simpa [deltas,List.map_append] using ht
  obtain ⟨xs,hx,_,hmem,hsum⟩ := realize hvalid hnd ht'
  refine ⟨lo,hi,hlo,hd,hr,xs,hx,by omega,fun x hx => hsmooth x (hmem x hx),?_⟩
  intro a ha b hb hne
  exact band_antichain hlo (narrow_ratio hd hn hr)
    (hsmooth a (hmem a ha)).1 (hsmooth b (hmem b hb)).1
    (hsmooth b (hmem b hb)).2.1 hne

/-- Overlapping certified local intervals transfer to a full cofinal
statement, without an average or a density-one conclusion. -/
theorem interval_chain_cover (L U : Nat→Nat)
    (hcofinal : ∀ n, ∃ j,n≤U j)
    (hjoin : ∀ j,L (j+1)≤U j+1) :
    ∀ n,L 0≤n → ∃ j,L j≤n ∧ n≤U j := by
  intro n hn
  obtain ⟨j,hj⟩ := hcofinal n
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : L j≤n
    · exact ⟨j,h,hj⟩
    · cases j with
      | zero => contradiction
      | succ j =>
        exact ih j (by omega) (by have := hjoin j; omega)

theorem cofinal_band_rep {num den : Nat} (L U : Nat→Nat)
    (hcofinal : ∀ n, ∃ j,n≤U j)
    (hjoin : ∀ j,L (j+1)≤U j+1)
    (hlocal : ∀ j n,L j≤n → n≤U j → BandRep num den n) :
    ∀ n,L 0≤n → BandRep num den n := by
  intro n hn
  obtain ⟨j,hL,hU⟩ := interval_chain_cover L U hcofinal hjoin n hn
  exact hlocal j n hL hU

def A0 : List Switch := [⟨24,27⟩]
def B0 : List Switch := [⟨30,32⟩,⟨36,40⟩]

/-- All differences exceed one, yet there is a complete snug interval.
The smooth summands are distinct; the interval is not asymptotic. -/
theorem actual_modular_switch_example :
    ∀ n, 93≤n → n≤96 → BandRep 3 4 n := by
  have hv : ∀ s∈A0++B0,s.lo≤s.hi := by decide
  have hnd : (support (A0++B0)).Nodup := by decide
  have hsm : ∀ x∈support (A0++B0),24≤x ∧ x≤40 ∧ Smooth235 x := by
    intro x hx
    have he : x=24 ∨ x=27 ∨ x=30 ∨ x=32 ∨ x=36 ∨ x=40 := by
      simpa [A0,B0,support] using hx
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,by decide,3,1,0,by decide⟩
    · exact ⟨by decide,by decide,0,3,0,by decide⟩
    · exact ⟨by decide,by decide,1,1,1,by decide⟩
    · exact ⟨by decide,by decide,5,0,0,by decide⟩
    · exact ⟨by decide,by decide,2,2,0,by decide⟩
    · exact ⟨by decide,by decide,3,0,1,by decide⟩
  have hres : ∀ r, r<2 → ∃ a∈subsetSums (deltas A0),0≤a ∧ a≤3 ∧ a%2=r := by
    intro r hr
    have he : r=0 ∨ r=1 := by omega
    rcases he with rfl|rfl
    · exact ⟨0,by decide,by decide,by decide,by decide⟩
    · exact ⟨3,by decide,by decide,by decide,by decide⟩
  have hprog : ∀ k, k≤3 → 2*k∈subsetSums (deltas B0) := by
    intro k hk
    have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases he with rfl|rfl|rfl|rfl <;> decide
  exact snug_switch_interval (lo:=24) (hi:=40) (m:=2) (L:=0) (U:=3) (K:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    A0 B0 hv hnd hsm hres hprog

#print axioms subset_append
#print axioms realize
#print axioms modular_glue
#print axioms complete_subset
#print axioms scaled_subset
#print axioms band_antichain
#print axioms narrow_ratio
#print axioms snug_switch_interval
#print axioms interval_chain_cover
#print axioms cofinal_band_rep
#print axioms actual_modular_switch_example
end Erdos123.ModularSwitch
