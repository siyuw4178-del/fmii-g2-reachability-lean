import G2Jan01W1Bank

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

noncomputable def unionRegions : List (Bill G u)→Finset (Fin n)
  | [] => ∅
  | B::L => B.region∪unionRegions L

theorem unionRegions_mem (L : List (Bill G u)) (v : Fin n) :
    v∈unionRegions L ↔ ∃ B∈L,v∈B.region := by
  classical
  induction L with
  | nil => simp [unionRegions]
  | cons B L ih =>
    simp only [unionRegions,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h|⟨Q,m,h⟩)
      · exact ⟨B,Or.inl rfl,h⟩
      · exact ⟨Q,Or.inr m,h⟩
    · rintro ⟨Q,m,h⟩
      rcases m with rfl|m
      · exact Or.inl h
      · exact Or.inr ⟨Q,m,h⟩

theorem unionRegions_size (L : List (Bill G u))
    (disjoint : L.Pairwise (fun A B=>Disjoint A.region B.region)) :
    (unionRegions L).card=stateBilling L := by
  classical
  induction L with
  | nil => simp [unionRegions,stateBilling]
  | cons B L ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp disjoint
    have d : Disjoint B.region (unionRegions L) := Finset.disjoint_left.mpr (by
      intro v hv hx
      obtain ⟨Q,hQ,hvQ⟩ := (unionRegions_mem L v).mp hx
      exact (Finset.disjoint_left.mp (hd Q hQ)) hv hvQ)
    simp only [unionRegions,stateBilling,List.map_cons,List.sum_cons]
    rw [Finset.card_union_of_disjoint d,ih ht]
    rfl

theorem state_budget (L : List (Bill G u))
    (disjoint : L.Pairwise (fun A B=>Disjoint A.region B.region)) :
    stateBilling L≤n := by
  rw [←unionRegions_size L disjoint]
  have h := Finset.card_le_card (Finset.subset_univ (unionRegions L))
  simpa using h

theorem witnesses_pairwise (L : List (Bill G u))
    (disjoint : L.Pairwise (fun A B=>Disjoint A.region B.region)) :
    (L.map Bill.witness).Pairwise (fun A B=>¬Adj A B) := by
  apply List.pairwise_map.mpr
  exact disjoint.imp (fun {A B} d h => by
    obtain ⟨v,hA,hB⟩ := h
    exact Finset.disjoint_left.mp d (A.witness_region v hA) (B.witness_region v hB))

theorem packing_budget (L : List (Bill G u)) (k : Nat) (pack : PackingBound G k)
    (disjoint : L.Pairwise (fun A B=>Disjoint A.region B.region)) : L.length≤k := by
  simpa using pack (L.map Bill.witness) (witnesses_pairwise L disjoint)

theorem exponential_bound (L : List (Bill G u)) :
    exponentBilling L≤2*L.length := by
  induction L with
  | nil => simp [exponentBilling]
  | cons B L ih =>
    have h := B.weight_bounds.2
    simp only [exponentBilling,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem exponent_gain (L : List (Bill G u))
    (zero : ∃ B∈L,B.weight=1) : exponentBilling L+1≤2*L.length := by
  induction L with
  | nil => obtain ⟨B,h,_⟩ := zero; simp at h
  | cons B L ih =>
    obtain ⟨Q,hQ,one⟩ := zero
    rcases List.mem_cons.mp hQ with e|h
    · subst Q
      have hL := exponential_bound L
      simp only [exponentBilling,List.map_cons,List.sum_cons,List.length_cons] at hL ⊢
      omega
    · have hL := ih ⟨Q,h,one⟩
      have hB := B.weight_bounds.2
      simp only [exponentBilling,List.map_cons,List.sum_cons,List.length_cons] at hL ⊢
      omega

theorem exponent_pos (L : List (Bill G u))
    (zero : ∃ B∈L,B.weight=1) : 0<exponentBilling L := by
  obtain ⟨B,hB,h1⟩ := zero
  have dm : B.weight∈L.map Bill.weight := List.mem_map.mpr ⟨B,hB,rfl⟩
  have hh := List.le_sum_of_mem dm
  change B.weight≤exponentBilling L at hh
  omega

/-- Original graph packing and exact original state budget, not just
arithmetic bounds on externally supplied multiplicities. -/
theorem actual_charge_budget (L : List (Bill G u)) (k : Nat) (pack : PackingBound G k)
    (disjoint : L.Pairwise (fun A B=>Disjoint A.region B.region))
    (up : Primitive u) (zero : ∃ B∈L,B.weight=1) :
    L.length≤k ∧ stateBilling L≤n ∧
    0<exponentBilling L ∧ exponentBilling L+1≤2*k ∧
    0<directionBank L ∧ directionBank L*dirLen u≤costBilling L ∧
    ∀ B∈L, scale (directionBank L) (inc u)∈SccGamma G B.parent := by
  have le := packing_budget L k pack disjoint
  have gain := exponent_gain L zero
  exact ⟨le,state_budget L disjoint,exponent_pos L zero,by omega,budget_bank L up zero⟩

/-- Distinct original SCCs necessarily charge disjoint regions. -/
theorem different_parent_disjoint (B D : Bill G u)
    (dist : ¬SameSCC G B.parent D.parent) : Disjoint B.region D.region := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact dist (same_trans ((component_mem _ _).mp (B.region_in_parent hx))
    (same_symm ((component_mem _ _).mp (D.region_in_parent hy))))

/-- Two genuinely different SCCs of the same zero-edge subgraph never
recharge a vertex of the original state graph. -/
theorem different_zero_disjoint {Z : Graph n} {a b : Fin n} (dist : ¬SameSCC Z a b) :
    Disjoint (component Z a) (component Z b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact dist (same_trans ((component_mem _ _).mp hx) (same_symm ((component_mem _ _).mp hy)))

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_charge_budget
#print axioms ILR.G2Jan01.W1.different_parent_disjoint
#print axioms ILR.G2Jan01.W1.different_zero_disjoint
