
import G2Jan01K2SkeletonActual

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

def Reaches (G : Graph n) (x y : Fin n) : Prop := ∃ p, Trace G x p y
def SameSCC (G : Graph n) (x y : Fin n) : Prop := Reaches G x y ∧ Reaches G y x

theorem reach_refl (v : Fin n) : Reaches G v v := ⟨[],.nil _⟩
theorem reach_trans {u v w : Fin n} : Reaches G u v → Reaches G v w → Reaches G u w := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  exact ⟨_,hp.append hq⟩
theorem same_refl (v : Fin n) : SameSCC G v v := ⟨reach_refl v,reach_refl v⟩
theorem same_symm {u v : Fin n} (h : SameSCC G u v) : SameSCC G v u := ⟨h.2,h.1⟩
theorem same_trans {u v w : Fin n} (h : SameSCC G u v) (g : SameSCC G v w) :
    SameSCC G u w := ⟨reach_trans h.1 g.1,reach_trans g.2 h.2⟩

/-- Exact no-return SCC property for actual states on a physical trace.
If the two ends of a subwalk are in one SCC then every intermediate
vertex belongs to it; one cannot leave and later re-enter a component. -/
theorem trace_component_convex {a b c : Fin n} {p q : List (Step n)}
    (hp : Trace G a p b) (hq : Trace G b q c) (hc : SameSCC G a c) : SameSCC G a b :=
  ⟨⟨p,hp⟩,reach_trans ⟨q,hq⟩ hc.2⟩

theorem circle_state_same (C : Circle G) (v : Fin n) (hv : v∈vertices C.trace) :
    SameSCC G C.root v := by
  obtain ⟨a,b,eq,_,ha,hb⟩ := C.simple.2.1.split_at_destination hv
  exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

theorem meeting_same_components {C D : Circle G} (h : Adj C D) :
    SameSCC G C.root D.root := by
  obtain ⟨v,hv,hw⟩ := h
  exact same_trans (circle_state_same C v hv) (same_symm (circle_state_same D v hw))

theorem at_most_two_cyclic_components (pack : PackingAtMostTwo G) (A B C : Circle G) :
    SameSCC G A.root B.root ∨ SameSCC G A.root C.root ∨ SameSCC G B.root C.root := by
  rcases three_circles_meet pack A B C with h|h|h
  · exact Or.inl (meeting_same_components h)
  · exact Or.inr (Or.inl (meeting_same_components h))
  · exact Or.inr (Or.inr (meeting_same_components h))

/-- When two distinct cyclic SCCs exist, any two cycles in either of them
must meet, since otherwise their original circles plus the opposite SCC
circle give a packing of three. -/
theorem two_components_each_packing_one (pack : PackingAtMostTwo G)
    (A B : Circle G) (dist : ¬SameSCC G A.root B.root) (C D : Circle G)
    (hc : SameSCC G A.root C.root) (hd : SameSCC G A.root D.root) :
    Adj C D := by
  rcases three_circles_meet pack C D B with h|h|h
  · exact h
  · exact False.elim (dist (same_trans hc (meeting_same_components h)))
  · exact False.elim (dist (same_trans hd (meeting_same_components h)))

/-- Any literal cycle in a closed loop-free decomposition must be absent
from its residual base. Precisely, a positive closed path cannot be simple. -/
theorem closed_base_zero {u : Fin n} {p : List (Step n)} (D : Decomposition G u u p) :
    D.base.length=0 := by
  by_contra hn
  have hpos : 0<D.base.length := by omega
  exact (List.nodup_cons.mp D.baseNodup).1 (Trace.end_in_dest D.baseTrace hpos)

/-- Two true same-end walks plus the same return path differ by an integer
combination of actual circle Parikh vectors, not by presumed membership
in the nonnegative semigroup. -/
theorem same_ends_lattice {u v : Fin n} {p b back : List (Step n)}
    (hp : Trace G u p v) (hb : Trace G u b v) (hback : Trace G v back u) :
    ∃ C D : List (Circle G),
      (redCount p : Int)-redCount b=(rSum C : Int)-rSum D ∧
      (blueCount p : Int)-blueCount b=(bSum C : Int)-bSum D := by
  obtain ⟨C⟩ := decompose (hp.append hback)
  obtain ⟨D⟩ := decompose (hb.append hback)
  have ec : C.base=[] := List.length_eq_zero_iff.mp (closed_base_zero C)
  have ed : D.base=[] := List.length_eq_zero_iff.mp (closed_base_zero D)
  have hr1 := C.exactRed
  have hr2 := D.exactRed
  have hb1 := C.exactBlue
  have hb2 := D.exactBlue
  simp only [ec,ed,redCount,blueCount,redCount_append,blueCount_append,Nat.zero_add] at hr1 hr2 hb1 hb2
  exact ⟨C.circles,D.circles,by omega,by omega⟩

/-- W2b §2: choose three short connecting walks and traverse both original
anchor circles fully. The connector cost below is state-only, ≤5n;
an outside fixed route of input-inclusive size ≤n makes the stated 6n. -/
theorem two_anchor_reference (pack : PackingAtMostTwo G)
    (A B : Circle G) (disj : ¬Adj A B) (u v : Fin n)
    (go : Reaches G u A.root) (mid : Reaches G A.root B.root)
    (leave : Reaches G B.root v) :
    ∃ b : List (Step n), Trace G u b v ∧ b.length≤5*n ∧
      (∀ z∈vertices A.trace, z∈u::vertices b) ∧
      (∀ z∈vertices B.trace, z∈u::vertices b) ∧
      (∀ C : Circle G, ∃ z, z∈vertices C.trace ∧ z∈u::vertices b) := by
  obtain ⟨p,hp⟩ := go
  obtain ⟨q,hq⟩ := mid
  obtain ⟨r,hr⟩ := leave
  obtain ⟨Dp⟩ := decompose hp
  obtain ⟨Dq⟩ := decompose hq
  obtain ⟨Dr⟩ := decompose hr
  let b := Dp.base++A.trace++Dq.base++B.trace++Dr.base
  have pbound := base_budget Dp
  have qbound := base_budget Dq
  have rbound := base_budget Dr
  have abound := A.simple.length_le
  have bbound := B.simple.length_le
  have btrace : Trace G u b v :=
    ((((Dp.baseTrace.append A.simple.2.1).append Dq.baseTrace).append B.simple.2.1).append Dr.baseTrace)
  have seenA (z : Fin n) (hz : z∈vertices A.trace) : z∈u::vertices b := by
    simp [b,vertices_append,List.mem_append,List.mem_cons]
    tauto
  have seenB (z : Fin n) (hz : z∈vertices B.trace) : z∈u::vertices b := by
    simp [b,vertices_append,List.mem_append,List.mem_cons]
    tauto
  refine ⟨b,btrace,?_,seenA,seenB,?_⟩
  · simp [b]; omega
  · intro C
    rcases (three_circles_meet pack A B C).resolve_left disj with h|h
    · obtain ⟨z,hz,hc⟩ := h
      exact ⟨z,hc,seenA z hz⟩
    · obtain ⟨z,hz,hc⟩ := h
      exact ⟨z,hc,seenB z hz⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.trace_component_convex
#print axioms ILR.G2Jan01.K2Skeleton.at_most_two_cyclic_components
#print axioms ILR.G2Jan01.K2Skeleton.two_components_each_packing_one
#print axioms ILR.G2Jan01.K2Skeleton.same_ends_lattice
#print axioms ILR.G2Jan01.K2Skeleton.two_anchor_reference

