import G2Jan01W1CanonicalZero

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

theorem component_eq_of_same {a b : Fin n} (h : SameSCC G a b) :
    component G a=component G b := by
  ext x
  rw [component_mem,component_mem]
  exact ⟨same_trans (same_symm h),same_trans h⟩

theorem oneSided_same {a b : Fin n} (h : SameSCC G a b) (ha : OneSided G u a) :
    OneSided G u b := by
  rcases ha with p|q
  · exact Or.inl (fun x p' h' sx => p x p' h' (same_trans h sx))
  · exact Or.inr (fun x p' h' sx => q x p' h' (same_trans h sx))

theorem zero_same_original {a b : Fin n} (h : SameSCC (zeroGraph G u) a b) :
    SameSCC G a b := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact ⟨⟨p,subgraph_trace (zeroGraph_sub G u) hp⟩,⟨q,subgraph_trace (zeroGraph_sub G u) hq⟩⟩

def EligibleZero (G : Graph n) (u : Fiber.G) (z : Fin n) : Prop :=
    OneSided G u z ∧ ∃ C : Circle (zeroGraph G u), CircleRegion (component (zeroGraph G u) z) C

def RankTwo (G : Graph n) (a : Fin n) : Prop :=
    ∃ C D : Circle G, CircleRegion (component G a) C ∧ CircleRegion (component G a) D ∧
      0<detN (circleVector C.trace) (circleVector D.trace)

theorem rankTwo_same {a b : Fin n} (h : SameSCC G a b) (hr : RankTwo G a) : RankTwo G b := by
  unfold RankTwo at *
  rwa [←component_eq_of_same h]

theorem eligible_same {a b : Fin n} (h : SameSCC (zeroGraph G u) a b)
    (hz : EligibleZero G u a) : EligibleZero G u b := by
  refine ⟨oneSided_same (zero_same_original h) hz.1,?_⟩
  rw [←component_eq_of_same h]
  exact hz.2

theorem eligible_from_actual_cycle {a : Fin n} {p : List (Step n)}
    (face : OneSided G u a) (c : SimpleCycle G a p) (z : detWalk u p=0) :
    EligibleZero G u a := by
  let C : Circle (zeroGraph G u) := ⟨a,p,zero_cycle_lift c z⟩
  exact ⟨face,C,(cycle_mem_component C).2⟩

noncomputable def reps (G : Graph n) : List (Fin n)→List (Fin n)
  | [] => []
  | a::L => by
    classical
    exact if ∃ b∈reps G L,SameSCC G a b then reps G L else a::reps G L

theorem reps_spec (G : Graph n) (L : List (Fin n)) :
    (∀ x∈L,∃ y∈reps G L,SameSCC G x y) ∧
    (reps G L).Pairwise (fun x y=>¬SameSCC G x y) := by
  classical
  induction L with
  | nil => simp [reps]
  | cons a L ih =>
    obtain ⟨cover,pair⟩ := ih
    by_cases h : ∃ b∈reps G L,SameSCC G a b
    · rw [reps,if_pos h]
      refine ⟨?_,pair⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h
      · exact cover x hx
    · rw [reps,if_neg h]
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun y hy same=>h ⟨y,hy,same⟩,pair⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨x,by simp,same_refl x⟩
      · obtain ⟨y,hy,s⟩ := cover x hx
        exact ⟨y,List.mem_cons_of_mem _ hy,s⟩

noncomputable def allReps (G : Graph n) := reps G (List.finRange n)

theorem allReps_cover (G : Graph n) (x : Fin n) :
    ∃ y∈allReps G,SameSCC G x y := (reps_spec G _).1 x (by simp [List.finRange])

theorem allReps_pair (G : Graph n) : (allReps G).Pairwise (fun x y=>¬SameSCC G x y) :=
  (reps_spec G _).2

noncomputable def newZero (z : Fin n) (h : EligibleZero G u z) : Bill G u :=
  zeroBillFrom z z (same_refl z) h.1 (Classical.choose h.2) (Classical.choose_spec h.2)

theorem newZero_spec (z : Fin n) (h : EligibleZero G u z) :
    (newZero z h).region=component (zeroGraph G u) z ∧
    (newZero z h).parent=z ∧ (newZero z h).weight=1 ∧
    (newZero z h).fee=directionPeriod (zeroGraph G u) (component (zeroGraph G u) z) u := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def RankBillNeeded (G : Graph n) (u : Fiber.G) (a : Fin n) : Prop :=
    RankTwo G a ∧ ¬∃ z, EligibleZero G u z ∧ SameSCC G a z

noncomputable def newRank (a : Fin n) (h : RankBillNeeded G u a) : Bill G u :=
  let C := Classical.choose h.1
  let H := Classical.choose_spec h.1
  let D := Classical.choose H
  let K := Classical.choose_spec H
  Bill.rankTwo a C D K.1 K.2.1 K.2.2

theorem newRank_spec (a : Fin n) (h : RankBillNeeded G u a) :
    (newRank a h).region=component G a ∧ (newRank a h).parent=a ∧ (newRank a h).weight=2 :=
  ⟨rfl,rfl,rfl⟩

noncomputable def zeroBills : List (Fin n)→List (Bill G u)
  | [] => []
  | z::L => by
    classical
    exact if h : EligibleZero G u z then newZero z h :: zeroBills L else zeroBills L

noncomputable def rankBills : List (Fin n)→List (Bill G u)
  | [] => []
  | a::L => by
    classical
    exact if h : RankBillNeeded G u a then newRank a h :: rankBills L else rankBills L

theorem zeroBills_spec (R : List (Fin n)) (B : Bill G u) :
    B∈zeroBills R ↔ ∃ z∈R, ∃ h : EligibleZero G u z, B=newZero z h := by
  classical
  induction R with
  | nil => simp [zeroBills]
  | cons z L ih =>
    by_cases h : EligibleZero G u z
    · simp only [zeroBills,dif_pos h,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨x,hx,hx',eq⟩)
        · exact ⟨z,Or.inl rfl,h,rfl⟩
        · exact ⟨x,Or.inr hx,hx',eq⟩
      · rintro ⟨x,he,hh,e⟩
        rcases he with rfl|he
        · exact Or.inl e
        · exact Or.inr ⟨x,he,hh,e⟩
    · simp only [zeroBills,dif_neg h,ih,List.mem_cons]
      constructor
      · rintro ⟨x,hx,hx',e⟩
        exact ⟨x,Or.inr hx,hx',e⟩
      · rintro ⟨x,hx,hh,e⟩
        rcases hx with rfl|hx
        · exact False.elim (h hh)
        · exact ⟨x,hx,hh,e⟩

theorem rankBills_spec (R : List (Fin n)) (B : Bill G u) :
    B∈rankBills R ↔ ∃ a∈R, ∃ h : RankBillNeeded G u a, B=newRank a h := by
  classical
  induction R with
  | nil => simp [rankBills]
  | cons z L ih =>
    by_cases h : RankBillNeeded G u z
    · simp only [rankBills,dif_pos h,List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨x,hx,hx',eq⟩)
        · exact ⟨z,Or.inl rfl,h,rfl⟩
        · exact ⟨x,Or.inr hx,hx',eq⟩
      · rintro ⟨x,he,hh,e⟩
        rcases he with rfl|he
        · exact Or.inl e
        · exact Or.inr ⟨x,he,hh,e⟩
    · simp only [rankBills,dif_neg h,ih,List.mem_cons]
      constructor
      · rintro ⟨x,hx,hx',e⟩
        exact ⟨x,Or.inr hx,hx',e⟩
      · rintro ⟨x,hx,hh,e⟩
        rcases hx with rfl|hx
        · exact False.elim (h hh)
        · exact ⟨x,hx,hh,e⟩

theorem zeroBills_disjoint (R : List (Fin n))
    (pair : R.Pairwise (fun x y=>¬SameSCC (zeroGraph G u) x y)) :
    (zeroBills R).Pairwise (fun A B : Bill G u=>Disjoint A.region B.region) := by
  classical
  induction R with
  | nil => simp [zeroBills]
  | cons z L ih =>
    obtain ⟨first,last⟩ := List.pairwise_cons.mp pair
    by_cases h : EligibleZero G u z
    · rw [zeroBills,dif_pos h]
      refine List.pairwise_cons.mpr ⟨?_,ih last⟩
      intro B hB
      obtain ⟨x,hx,hh,rfl⟩ := (zeroBills_spec L B).mp hB
      rw [(newZero_spec z h).1,(newZero_spec x hh).1]
      exact different_zero_disjoint (first x hx)
    · rw [zeroBills,dif_neg h]
      exact ih last

theorem rankBills_disjoint (R : List (Fin n))
    (pair : R.Pairwise (fun x y=>¬SameSCC G x y)) :
    (rankBills R).Pairwise (fun A B : Bill G u=>Disjoint A.region B.region) := by
  classical
  induction R with
  | nil => simp [rankBills]
  | cons z L ih =>
    obtain ⟨first,last⟩ := List.pairwise_cons.mp pair
    by_cases h : RankBillNeeded G u z
    · rw [rankBills,dif_pos h]
      refine List.pairwise_cons.mpr ⟨?_,ih last⟩
      intro B hB
      obtain ⟨x,hx,hh,rfl⟩ := (rankBills_spec L B).mp hB
      apply different_parent_disjoint
      simpa [(newRank_spec z h).2.1,(newRank_spec x hh).2.1] using first x hx
    · rw [rankBills,dif_neg h]
      exact ih last

noncomputable def canonicalBank (G : Graph n) (u : Fiber.G) : List (Bill G u) :=
  rankBills (allReps G) ++ zeroBills (allReps (zeroGraph G u))

theorem canonicalBank_disjoint (G : Graph n) (u : Fiber.G) :
    (canonicalBank G u).Pairwise (fun A B=>Disjoint A.region B.region) := by
  rw [canonicalBank,List.pairwise_append]
  refine ⟨rankBills_disjoint _ (allReps_pair G),zeroBills_disjoint _ (allReps_pair _),?_⟩
  intro B hB D hD
  obtain ⟨x,hx,h,rfl⟩ := (rankBills_spec _ B).mp hB
  obtain ⟨z,hz,c,rfl⟩ := (zeroBills_spec _ D).mp hD
  apply different_parent_disjoint
  rw [(newRank_spec x h).2.1,(newZero_spec z c).2.1]
  exact fun hs => h.2 ⟨z,c,hs⟩

/-- Every compatible zero component, including all actual circle labels,
is charged exactly once as a canonical zero graph SCC. -/
theorem canonical_zero_cover (z : Fin n) (h : EligibleZero G u z) :
    ∃ B∈canonicalBank G u, B.region=component (zeroGraph G u) z ∧ B.weight=1 ∧
      B.fee=directionPeriod (zeroGraph G u) (component (zeroGraph G u) z) u ∧
      SameSCC G B.parent z := by
  obtain ⟨w,hw,sw⟩ := allReps_cover (zeroGraph G u) z
  have eligibleW := eligible_same sw h
  let B := newZero w eligibleW
  have hB := (zeroBills_spec (allReps (zeroGraph G u)) B).mpr ⟨w,hw,eligibleW,rfl⟩
  have s := newZero_spec w eligibleW
  have sameC := component_eq_of_same sw
  refine ⟨B,List.mem_append_right _ hB,s.1.trans sameC.symm,s.2.2.1,?_,?_⟩
  · rw [s.2.2.2,sameC]
  · rw [s.2.1]
    exact same_symm (zero_same_original sw)

theorem canonical_rank_cover (a : Fin n) (rank : RankTwo G a) :
    ∃ B∈canonicalBank G u, SameSCC G B.parent a := by
  classical
  by_cases zero : ∃ z,EligibleZero G u z ∧ SameSCC G a z
  · obtain ⟨z,hz,same⟩ := zero
    obtain ⟨B,hB,_,_,_,hs⟩ := canonical_zero_cover z hz
    exact ⟨B,hB,same_trans hs (same_symm same)⟩
  · obtain ⟨w,hw,sw⟩ := allReps_cover G a
    have need : RankBillNeeded G u w := ⟨rankTwo_same sw rank,by
      rintro ⟨z,hz,same⟩
      exact zero ⟨z,hz,same_trans sw same⟩⟩
    let B := newRank w need
    have m := (rankBills_spec (allReps G) B).mpr ⟨w,hw,need,rfl⟩
    refine ⟨B,List.mem_append_left _ m,?_⟩
    rw [(newRank_spec w need).2.1]
    exact same_symm sw

/-- W1 §2 genuine finite all-SCC budget, no externally specified list:
the canonical bank covers every rank-two SCC and every compatible zero
component, with one directional multiplier and no state double-charge. -/
theorem canonical_direction_account (G : Graph n) (u : Fiber.G) (k : Nat)
    (up : Primitive u) (pack : PackingBound G k) (real : ∃ z, EligibleZero G u z) :
    let L := canonicalBank G u
    let t := directionBank L
    L.length≤k ∧ stateBilling L≤n ∧
    0<exponentBilling L ∧ exponentBilling L+1≤2*k ∧
    0<t ∧ t*dirLen u≤costBilling L ∧
    (∀ a,RankTwo G a → scale t (inc u)∈SccGamma G a) ∧
    (∀ z,EligibleZero G u z → directionPeriod (zeroGraph G u) (component (zeroGraph G u) z) u∣t) := by
  let L := canonicalBank G u
  obtain ⟨z,hz⟩ := real
  obtain ⟨B,hB,_,wt,_,_⟩ := canonical_zero_cover z hz
  have h := actual_charge_budget L k pack (canonicalBank_disjoint G u) up ⟨B,hB,wt⟩
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,?_,?_⟩
  · intro a rank
    obtain ⟨Q,hQ,same⟩ := canonical_rank_cover a rank
    have m := h.2.2.2.2.2.2 Q hQ
    unfold SccGamma at m ⊢
    rwa [component_eq_of_same same] at m
  · intro z hz
    obtain ⟨B,hB,_,_,fee,_⟩ := canonical_zero_cover z hz
    rw [←fee]
    exact bankLCM_dvd (List.mem_map.mpr ⟨B,hB,rfl⟩ : B.fee∈L.map Bill.fee)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.canonical_direction_account
#print axioms ILR.G2Jan01.W1.canonicalBank_disjoint
#print axioms ILR.G2Jan01.W1.canonical_zero_cover
#print axioms ILR.G2Jan01.W1.canonical_rank_cover
