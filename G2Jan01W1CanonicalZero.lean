import G2Jan01W1PackingBudget

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

def detWalk (u : Fiber.G) (p : List (Step n)) : Int :=
    detN u (circleVector p)

theorem detWalk_append (u : Fiber.G) (p q : List (Step n)) :
    detWalk u (p++q)=detWalk u p+detWalk u q := by
  simp [detWalk,detN,height,inc,circleVector,Int.ofNat_add,Int.mul_add]
  omega

/-- An edge belongs to a literal zero-height closed directed walk iff
there exists a real reverse return trace balancing that edge. -/
def ZeroEligible (G : Graph n) (u : Fiber.G) (c : Bool) (x y : Fin n) : Prop :=
    edge G c x y=true ∧
    ∃ q,Trace G y q x ∧ detWalk u ([(c,y)]++q)=0

noncomputable def zeroGraph (G : Graph n) (u : Fiber.G) : Graph n := by
  classical
  exact ⟨fun x y=>decide (ZeroEligible G u true x y),fun x y=>decide (ZeroEligible G u false x y)⟩

theorem zeroGraph_spec (G : Graph n) (u : Fiber.G) (c : Bool) (x y : Fin n) :
    edge (zeroGraph G u) c x y=true ↔ ZeroEligible G u c x y := by
  classical
  cases c <;> simp [zeroGraph,edge]

theorem zeroGraph_sub (G : Graph n) (u : Fiber.G) : Subgraph (zeroGraph G u) G :=
  fun c x y h=>((zeroGraph_spec G u c x y).mp h).1

theorem zero_trace_reverse {x y : Fin n} {p : List (Step n)}
    (h : Trace (zeroGraph G u) x p y) :
    ∃ q, Trace G y q x ∧ detWalk u q = -detWalk u p := by
  induction h with
  | nil x => exact ⟨[],Trace.nil _,by simp [detWalk,detN,height,inc,circleVector,redCount,blueCount]⟩
  | @cons x z y c p edge0 tail ih =>
    obtain ⟨ht,back,backTr,cost⟩ := (zeroGraph_spec G u c x z).mp edge0
    obtain ⟨q,qTr,eq⟩ := ih
    refine ⟨q++back,qTr.append backTr,?_⟩
    rw [detWalk_append] at cost ⊢
    have eq2 : detWalk u ((c,z)::p)=detWalk u [(c,z)]+detWalk u p := by simpa only [List.singleton_append] using detWalk_append u [(c,z)] p
    rw [eq2]
    omega

/-- An entire original zero-height closed walk lies in the canonical
zero graph. This includes repeated vertices; no selected potential is used. -/
theorem zero_trace_of_return {x y : Fin n} {p back : List (Step n)}
    (h : Trace G x p y) (ret : Trace G y back x)
    (equal : detWalk u p+detWalk u back=0) :
    Trace (zeroGraph G u) x p y := by
  induction h generalizing back with
  | nil x => exact .nil _
  | @cons x z y c p hg ht ih =>
    have firstTr : Trace G x [(c,z)] z := .cons hg (.nil _)
    have e : detWalk u ((c,z)::p)=detWalk u [(c,z)]+detWalk u p := by simpa only [List.singleton_append] using detWalk_append u [(c,z)] p
    have ez : ZeroEligible G u c x z := by
      refine ⟨hg,p++back,ht.append ret,?_⟩
      rw [detWalk_append,detWalk_append]
      omega
    have backTr := ret.append firstTr
    have rhs : detWalk u p+detWalk u (back++[(c,z)])=0 := by rw [detWalk_append]; omega
    exact .cons ((zeroGraph_spec G u c x z).mpr ez) (ih backTr rhs)

theorem zero_closed_trace {x : Fin n} {p : List (Step n)}
    (h : Trace G x p x) (z : detWalk u p=0) :
    Trace (zeroGraph G u) x p x := by
  apply zero_trace_of_return h (Trace.nil x)
  simpa [detWalk,detN,height,inc,circleVector,redCount,blueCount] using z

theorem zero_cycle_lift {x : Fin n} {p : List (Step n)}
    (h : SimpleCycle G x p) (z : detWalk u p=0) :
    SimpleCycle (zeroGraph G u) x p :=
  ⟨h.1,zero_closed_trace h.2.1 z,h.2.2⟩

theorem zero_component_in_original (z : Fin n) :
    component (zeroGraph G u) z⊆component G z := by
  intro x hx
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := (component_mem z x).mp hx
  exact (component_mem z x).mpr
    ⟨⟨p,subgraph_trace (zeroGraph_sub G u) hp⟩,⟨q,subgraph_trace (zeroGraph_sub G u) hq⟩⟩

def OneSided (G : Graph n) (u : Fiber.G) (a : Fin n) : Prop :=
    (∀ x p,Trace G x p x → SameSCC G a x → 0≤detWalk u p) ∨
    (∀ x p,Trace G x p x → SameSCC G a x → detWalk u p≤0)

/-- In a compatible original SCC the canonical zero graph contains no
nonzero-height cycle. The proof reverses each canonical edge by its real
ground-truth complementary trace; both resulting loops lie in the same
original SCC. This makes the canonical graph independent of sign. -/
theorem zero_closed_height {a x : Fin n}
    (face : OneSided G u a) (sx : SameSCC G a x)
    {p : List (Step n)} (cyc : Trace (zeroGraph G u) x p x) : detWalk u p=0 := by
  obtain ⟨q,hq,eq⟩ := zero_trace_reverse cyc
  have pG := subgraph_trace (zeroGraph_sub G u) cyc
  rcases face with pos|neg
  · have hp := pos x p pG sx
    have hq := pos x q hq sx
    omega
  · have hp := neg x p pG sx
    have hq := neg x q hq sx
    omega

theorem zero_component_all {a z : Fin n} (face : OneSided G u a)
    (h : SameSCC G a z) :
    ∀ v∈regionVectors (zeroGraph G u) (component (zeroGraph G u) z), detN u v=0 := by
  intro v hv
  obtain ⟨x,p,⟨hc,inside⟩,rfl⟩ := (regionVectors_spec _ _ _).mp hv
  have xz : x∈component (zeroGraph G u) z := inside x (Trace.end_in_dest hc.2.1 hc.1)
  have sa : SameSCC G a x := same_trans h ((component_mem z x).mp (zero_component_in_original z xz))
  exact zero_closed_height face sa hc.2.1

theorem zero_component_subset {a z : Fin n} (same : SameSCC G a z) :
    component (zeroGraph G u) z⊆component G a := by
  intro x hx
  have s := ((component_mem z x).mp (zero_component_in_original z hx))
  exact (component_mem a x).mpr (same_trans same s)

/-- Exact canonical zero block from the original graph's true zero loop,
rather than selected externally supplied vector data. -/
noncomputable def zeroBillFrom (a z : Fin n) (same : SameSCC G a z)
    (face : OneSided G u a) (C : Circle (zeroGraph G u))
    (cIn : CircleRegion (component (zeroGraph G u) z) C) : Bill G u :=
  Bill.zero (zeroGraph G u) (zeroGraph_sub G u) a z
    (zero_component_subset same) (zero_component_all face same) C cIn

/-- Any actual input-compatible edge with a nonnegative reduced potential
is a zero edge on a closed zero loop independently of potential choice.
The actual potential-to-loop direction requires a real zero return,
not merely a local zero edge. -/
def reduced (u : Fiber.G) (h : Fin n→Int) (c : Bool) (x y : Fin n) : Int :=
    detWalk u [(c,y)]+h x-h y

def ReducedNonnegative (G : Graph n) (u : Fiber.G) (h : Fin n→Int) : Prop :=
    ∀ c x y,edge G c x y=true → 0≤reduced u h c x y

theorem trace_reduced_nonnegative (h : Fin n→Int) (hn : ReducedNonnegative G u h)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) :
    0≤detWalk u p+h x-h y := by
  induction tr with
  | nil x => simp [detWalk,detN,height,inc,circleVector,redCount,blueCount]
  | @cons x z y c p e ht ih =>
    have a := hn c x z e
    have eq : detWalk u ((c,z)::p)=detWalk u [(c,z)]+detWalk u p := by simpa only [List.singleton_append] using detWalk_append u [(c,z)] p
    rw [eq]
    unfold reduced at a
    omega

theorem canonical_edge_reduced_zero {h : Fin n→Int}
    (hn : ReducedNonnegative G u h) {x y : Fin n} {c : Bool}
    (z : ZeroEligible G u c x y) : reduced u h c x y=0 := by
  obtain ⟨e,p,t,eq⟩ := z
  have pos := hn c x y e
  have neg := trace_reduced_nonnegative h hn t
  rw [detWalk_append] at eq
  unfold reduced at *
  omega

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.zero_cycle_lift
#print axioms ILR.G2Jan01.W1.zero_closed_height
#print axioms ILR.G2Jan01.W1.zero_component_all
#print axioms ILR.G2Jan01.W1.canonical_edge_reduced_zero
