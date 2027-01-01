import G2Jan01W1ZeroPeriod

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton

/-- The true graph parameter: no list of pairwise vertex-disjoint actual
simple directed cycles has length greater than k. -/
def PackingBound (G : Graph n) (k : Nat) : Prop :=
    ∀ cs : List (Circle G), cs.Pairwise (fun C D => ¬Adj C D) → cs.length≤k

inductive Bill (G : Graph n) (u : Fiber.G) where
  | rankTwo (a : Fin n) (C D : Circle G)
      (cInside : CircleRegion (component G a) C)
      (dInside : CircleRegion (component G a) D)
      (independent : 0<detN (circleVector C.trace) (circleVector D.trace))
  | zero (Z : Graph n) (subgraph : Subgraph Z G) (a z : Fin n)
      (inside : component Z z⊆component G a)
      (all : ∀ v∈regionVectors Z (component Z z), detN u v=0)
      (someCircle : Circle Z) (cycInside : CircleRegion (component Z z) someCircle)

variable {n : Nat} {G : Graph n} {u : Fiber.G}

namespace Bill

noncomputable def region : Bill G u → Finset (Fin n)
  | rankTwo a .. => component G a
  | zero Z _ _ z .. => component Z z

def parent : Bill G u → Fin n
  | rankTwo a .. => a
  | zero _ _ a .. => a

def weight : Bill G u → Nat
  | rankTwo .. => 2
  | zero .. => 1

noncomputable def fee : Bill G u → Nat
  | rankTwo a .. => (SccGamma G a).index
  | zero Z _ _ z .. => directionPeriod Z (component Z z) u

noncomputable def size (B : Bill G u) : Nat := B.region.card
noncomputable def cost (B : Bill G u) : Nat := B.size^B.weight

def witness : (B : Bill G u) → Circle G
  | rankTwo _ C .. => C
  | zero _ sub _ _ _ _ C _ => ⟨C.root,C.trace,subgraph_cycle sub C.simple⟩

theorem witness_region (B : Bill G u) : CircleRegion B.region B.witness := by
  cases B with
  | rankTwo _ _ _ c _ _ => exact c
  | zero _ _ _ _ _ _ _ c => exact c

theorem region_in_parent (B : Bill G u) : B.region⊆component G B.parent := by
  cases B with
  | rankTwo => exact fun _ h=>h
  | zero _ _ _ _ h _ _ _ => exact h

theorem weight_bounds (B : Bill G u) : 1≤B.weight ∧ B.weight≤2 := by
  cases B <;> simp [weight]

theorem fee_region (B : Bill G u) (up : Primitive u) :
    0<B.fee ∧ B.fee≤B.cost ∧ scale B.fee (inc u)∈SccGamma G B.parent ∧
    (B.weight=1 → B.fee*dirLen u≤B.size) := by
  cases B with
  | rankTwo a C D cs ds independent =>
    have h := actual_index_from_region G (component G a) (u:=C.root) (v:=D.root)
      ⟨C.simple,cs⟩ ⟨D.simple,ds⟩ independent
    exact ⟨h.1,h.2,index_vector_mem _ _,by simp [weight]⟩
  | zero Z sub a z inside all C c =>
    have h := direction_period_exact Z (component Z z) u up all ⟨C.root,C.trace,C.simple,c⟩
    have ss : 1≤dirLen u := dirLen_pos up
    have e := Nat.mul_le_mul_left (directionPeriod Z (component Z z) u) ss
    refine ⟨h.1,?_,subgraph_gamma sub inside h.2.2.1,fun _=>h.2.1⟩
    change directionPeriod Z (component Z z) u≤(component Z z).card^1
    rw [pow_one]
    simpa only [Nat.mul_one] using e.trans h.2.1

theorem size_positive (B : Bill G u) : 0<B.size := by
  have h := circle_card_region (witness_region B)
  have pos := B.witness.simple.1
  exact lt_of_lt_of_le pos h

theorem fee_div_length (Z : Graph n) (sub : Subgraph Z G) (a z : Fin n)
    (inside : component Z z⊆component G a)
    (all : ∀ v∈regionVectors Z (component Z z), detN u v=0)
    (C : Circle Z) (c : CircleRegion (component Z z) C) (up : Primitive u)
    {x : Fin n} {p : List (Step n)} (h : CycleInside Z (component Z z) x p) :
    (Bill.zero Z sub a z inside all C c).fee*dirLen u ∣ p.length := by
  have exactP := (direction_period_exact Z (component Z z) u up all ⟨C.root,C.trace,C.simple,c⟩).2.2.2
  have e := exactP (circleVector p) ((regionVectors_spec _ _ _).mpr ⟨x,p,h,rfl⟩)
  simpa [fee,dirLen,circleVector,counts_length] using e

end Bill

def bankLCM (L : List Nat) : Nat := L.foldr Nat.lcm 1

theorem bankLCM_pos {L : List Nat} (pos : ∀ a∈L,0<a) : 0<bankLCM L := by
  induction L with
  | nil => decide
  | cons a L ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (pos a (by simp)))
      (Nat.ne_of_gt (ih (fun a h=>pos a (List.mem_cons_of_mem _ h)))))

theorem bankLCM_dvd {L : List Nat} {a : Nat} (h : a∈L) : a∣bankLCM L := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    change a∣Nat.lcm b (bankLCM L)
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem bankLCM_dvd_prod (L : List Nat) : bankLCM L∣L.prod := by
  induction L with
  | nil => decide
  | cons a L ih =>
    apply Nat.lcm_dvd
    · exact dvd_mul_right _ _
    · exact dvd_trans ih (dvd_mul_left _ _)

noncomputable def directionBank (L : List (Bill G u)) := bankLCM (L.map Bill.fee)
noncomputable def stateBilling (L : List (Bill G u)) := (L.map Bill.size).sum
noncomputable def costBilling (L : List (Bill G u)) := (L.map Bill.cost).prod
def exponentBilling (L : List (Bill G u)) := (L.map Bill.weight).sum

theorem list_prod_monotonic {α : Type} (L : List α) (f g : α→Nat)
    (le : ∀ a∈L,f a≤g a) : (L.map f).prod≤(L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (le a (by simp)) (ih (fun a h=>le a (List.mem_cons_of_mem _ h)))

theorem fee_prod_absorb (L : List (Bill G u)) (up : Primitive u)
    (hasZero : ∃ B∈L, B.weight=1) :
    (L.map Bill.fee).prod*dirLen u≤costBilling L := by
  induction L with
  | nil => obtain ⟨B,h,_⟩ := hasZero; simp at h
  | cons B L ih =>
    obtain ⟨Q,hQ,hQzero⟩ := hasZero
    rcases List.mem_cons.mp hQ with e|h
    · subst Q
      have hb := (B.fee_region up).2.2.2 hQzero
      have hcost : B.fee*dirLen u≤B.cost := by
        simpa [Bill.cost,hQzero] using hb
      have hL := list_prod_monotonic L Bill.fee Bill.cost (fun a _ => (a.fee_region up).2.1)
      simp only [costBilling,List.map_cons,List.prod_cons]
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul hcost hL
    · have hL := ih ⟨Q,h,hQzero⟩
      simp only [costBilling,List.map_cons,List.prod_cons] at hL ⊢
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (B.fee_region up).2.1 hL

theorem budget_bank (L : List (Bill G u)) (up : Primitive u)
    (zero : ∃ B∈L,B.weight=1) :
    0<directionBank L ∧ directionBank L*dirLen u≤costBilling L ∧
    ∀ B∈L, scale (directionBank L) (inc u)∈SccGamma G B.parent := by
  have pos : ∀ a∈L.map Bill.fee,0<a := by
    intro a ha; obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    exact (B.fee_region up).1
  have bankPos := bankLCM_pos pos
  have dp : directionBank L≤(L.map Bill.fee).prod := by
    have posProd : ∀ ls : List Nat, (∀ a∈ls,0<a) → 0<ls.prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons a ls ih =>
        intro hs
        exact Nat.mul_pos (hs a (by simp)) (ih (fun t ht=>hs t (List.mem_cons_of_mem _ ht)))
    have pp := posProd _ pos
    exact Nat.le_of_dvd pp (bankLCM_dvd_prod _)
  refine ⟨bankPos,(Nat.mul_le_mul_right _ dp).trans (fee_prod_absorb L up zero),?_⟩
  intro B hB
  have mem : B.fee∈L.map Bill.fee := List.mem_map.mpr ⟨B,hB,rfl⟩
  obtain ⟨l,e⟩ := bankLCM_dvd mem
  change directionBank L=B.fee*l at e
  have hm := (B.fee_region up).2.2.1
  have hS := (SccGamma G B.parent).nsmul_mem hm l
  have e' : l • scale B.fee (inc u)=scale (directionBank L) (inc u) := by
    ext <;> simp [scale,e,nsmul_eq_mul,Int.ofNat_mul] <;> ring
  rwa [e'] at hS

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.budget_bank
#print axioms ILR.G2Jan01.W1.fee_prod_absorb
#print axioms ILR.G2Jan01.W1.Bill.fee_div_length
