import G2Jan01W1Directions

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

def CycleAt (G : Graph n) (x : Fin n) (C : Circle G) : Prop :=
    CircleRegion (component G x) C

def Cyclic (G : Graph n) (x : Fin n) : Prop := ∃ C : Circle G,CycleAt G x C

/-- Paper class A in true-trace form: there is no path linking two
different rank-one SCCs of different directions with only acyclic
internal SCCs. Repetitions inside either endpoint SCC are harmless. -/
def ClassA (G : Graph n) : Prop :=
  ∀ x y p,Trace G x p y→¬SameSCC G x y→¬RankTwo G x→¬RankTwo G y→
    (∀ z∈x::vertices p,SameSCC G x z∨SameSCC G y z∨¬Cyclic G z)→
    ∀ C D : Circle G,CycleAt G x C→CycleAt G y D→detN (circleVector C.trace) (circleVector D.trace)=0

theorem rankOne_parallel {x : Fin n} (rank : ¬RankTwo G x)
    (C D : Circle G) (hC : CycleAt G x C) (hD : CycleAt G x D) :
    detN (circleVector C.trace) (circleVector D.trace)=0 := by
  by_cases p : 0<detN (circleVector C.trace) (circleVector D.trace)
  · exact False.elim (rank ⟨C,D,hC,hD,p⟩)
  · by_cases q : detN (circleVector C.trace) (circleVector D.trace)<0
    · have pos : 0<detN (circleVector D.trace) (circleVector C.trace) := by rw [det_reverse (circleVector D.trace)]; omega
      exact False.elim (rank ⟨D,C,hD,hC,pos⟩)
    · omega

theorem circle_slope_eq_iff (C D : Circle G) :
    slope (circleVector C.trace)=slope (circleVector D.trace) ↔
    detN (circleVector C.trace) (circleVector D.trace)=0 := by
  have a := positive_cycle_len C.simple
  have b := positive_cycle_len D.simple
  constructor
  · intro e
    have p := (slope_le_det a b).mp e.le
    have q := (slope_le_det b a).mp e.symm.le
    rw [det_reverse (circleVector D.trace)] at q
    omega
  · intro e
    apply le_antisymm
    · exact (slope_le_det a b).mpr (by omega)
    · rw [det_reverse (circleVector C.trace)] at e
      exact (slope_le_det b a).mpr (by omega)

theorem cycleAt_same {x y : Fin n} (same : SameSCC G x y) (C : Circle G) :
    CycleAt G x C↔CycleAt G y C := by
  unfold CycleAt
  rw [component_eq_of_same same]

/-- The paper's adjacent cyclic-component condition propagates along
an arbitrary actual trace as long as no encountered SCC has rank two. -/
theorem acyclic_between_propagates (A : ClassA G) {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y)
    (noRank : ∀ z∈x::vertices p,¬RankTwo G z)
    (C D : Circle G)
    (hc : ∃ z∈x::vertices p,CycleAt G z C)
    (hd : ∃ z∈x::vertices p,CycleAt G z D) :
    slope (circleVector C.trace)=slope (circleVector D.trace) := by
  induction tr generalizing C D with
  | nil x =>
    obtain ⟨z,hz,hc⟩ := hc
    obtain ⟨w,hw,hd⟩ := hd
    simp [vertices] at hz hw
    subst z w
    exact (circle_slope_eq_iff C D).mpr (rankOne_parallel (noRank x (by simp)) C D hc hd)
  | @cons x v y c p e tail ih =>
    have noTail : ∀ z∈v::vertices p,¬RankTwo G z := fun z hz=>noRank z (List.mem_cons_of_mem _ hz)
    have nX := noRank x (by simp)
    have connect : ∀ S T : Circle G,CycleAt G x S→(∃ z∈v::vertices p,CycleAt G z T)→
        slope (circleVector S.trace)=slope (circleVector T.trace) := by
      intro S T hS hT
      obtain ⟨z,hz,hZ⟩ := hT
      obtain ⟨w,a,b,eq,ha,hb,hc,first⟩ := Trace.first_hit tail (Cyclic G) ⟨z,hz,T,hZ⟩
      obtain ⟨Q,hQ⟩ := hc
      have hw : w∈v::vertices p := by
        have e := Trace.endpoint_in_seen ha
        rw [eq,vertices_append]
        rcases List.mem_cons.mp e with rfl|e
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ e)
      have firstS : slope (circleVector S.trace)=slope (circleVector Q.trace) := by
        apply (circle_slope_eq_iff S Q).mpr
        classical
        by_cases same : SameSCC G x w
        · exact rankOne_parallel nX S Q hS ((cycleAt_same same Q).mpr hQ)
        · have pre : Trace G x ((c,v)::a) w := Trace.cons e ha
          have between : ∀ t∈x::vertices ((c,v)::a), SameSCC G x t∨SameSCC G w t∨¬Cyclic G t := by
            intro t ht
            rcases List.mem_cons.mp ht with ht|ht
            · subst t
              exact Or.inl (same_refl x)
            · change t∈v::vertices a at ht
              rw [Trace.seen_split_end ha] at ht
              rcases List.mem_append.mp ht with h|h
              · exact Or.inr (Or.inr (first t h))
              · have z := List.mem_singleton.mp h
                subst t
                exact Or.inr (Or.inl (same_refl w))
          exact A x w _ pre same nX (noTail w hw) between S Q hS hQ
      have next := ih noTail Q T ⟨w,hw,hQ⟩ ⟨z,hz,hZ⟩
      exact firstS.trans next
    obtain ⟨s,hs,hC⟩ := hc
    obtain ⟨t,ht,hD⟩ := hd
    rcases List.mem_cons.mp hs with hs|hs
    · subst s
      rcases List.mem_cons.mp ht with ht|ht
      · subst t
        exact (circle_slope_eq_iff C D).mpr (rankOne_parallel nX C D hC hD)
      · exact connect C D hC ⟨t,ht,hD⟩
    · rcases List.mem_cons.mp ht with ht|ht
      · subst t
        exact (connect D C hD ⟨s,hs,hC⟩).symm
      · exact ih noTail C D ⟨s,hs,hC⟩ ⟨t,ht,hD⟩

/-- A literal true rank-two route visits an original rank-two SCC in
exactly the class A of the paper; no external path-rank oracle. -/
theorem route_rank_two_has_scc (A : ClassA G) {x y : Fin n} {old : List (Step n)}
    (tr : Trace G x old y) (C D : Circle (routeGraph G x old))
    (independent : detN (circleVector C.trace) (circleVector D.trace)≠0) :
    ∃ z∈x::vertices old, RankTwo G z := by
  classical
  by_contra no
  have noRank : ∀ z∈x::vertices old,¬RankTwo G z :=
    fun z hz r=>no ⟨z,hz,r⟩
  obtain ⟨z,hz,sameC⟩ := route_circle_seen_scc C
  obtain ⟨w,hw,sameD⟩ := route_circle_seen_scc D
  have sub := routeGraph_sub G x old
  let C' : Circle G := ⟨C.root,C.trace,subgraph_cycle sub C.simple⟩
  let D' : Circle G := ⟨D.root,D.trace,subgraph_cycle sub D.simple⟩
  have sc : SameSCC G z C.root := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := sameC
    exact ⟨⟨p,subgraph_trace sub hp⟩,⟨q,subgraph_trace sub hq⟩⟩
  have sd : SameSCC G w D.root := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := sameD
    exact ⟨⟨p,subgraph_trace sub hp⟩,⟨q,subgraph_trace sub hq⟩⟩
  have cC : CycleAt G z C' := fun v hv=>(component_mem _ _).mpr (same_trans sc (circle_state_same C' v hv))
  have cD : CycleAt G w D' := fun v hv=>(component_mem _ _).mpr (same_trans sd (circle_state_same D' v hv))
  have eq := acyclic_between_propagates A tr noRank C' D' ⟨z,hz,cC⟩ ⟨w,hw,cD⟩
  exact independent ((circle_slope_eq_iff C' D').mp eq)

theorem original_component_in_route_gamma {x : Fin n} {old : List (Step n)} {z : Fin n}
    (seen : z∈x::vertices old) :
    SccGamma G z≤Gamma (routeGraph G x old) Finset.univ := by
  unfold SccGamma
  apply (AddSubgroup.closure_le _).mpr
  rintro v ⟨r,p,⟨cyc,ins⟩,rfl⟩
  have rootSame := (component_mem _ _).mp (ins _ (Trace.end_in_dest cyc.2.1 cyc.1))
  have full : ∀ c a b,SameSCC G z a→SameSCC G z b→edge G c a b=true→edge (routeGraph G x old) c a b=true := by
    intro c a b ha hb e
    exact (routeGraph_spec G x old c a b).mpr
      ⟨e,Or.inl ⟨same_trans (same_symm ha) hb,z,seen,same_symm ha⟩⟩
  have tr := complete_component_trace full rootSame rootSame cyc.2.1
  exact cycle_mem_gamma ⟨⟨cyc.1,tr,cyc.2.2⟩,by simp⟩

/-- Every common canonical directional shift is in every genuine
rank-two chosen route lattice in class A, irrespective of which
actual SCC achieved the rank. -/
theorem directional_shift_route (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    {x y : Fin n} {old : List (Step n)} (tr : Trace G x old y)
    (C D : Circle (routeGraph G x old))
    (independent : detN (circleVector C.trace) (circleVector D.trace)≠0)
    (u : Fiber.G) (actual : ActualDirection G u) :
    scale (directionBank (canonicalBank G u)) (inc u)∈Gamma (routeGraph G x old) Finset.univ := by
  obtain ⟨z,hz,rank⟩ := route_rank_two_has_scc A tr C D independent
  obtain ⟨up,_,real⟩ := actual
  have h := canonical_direction_account G u k up pack real
  exact original_component_in_route_gamma hz (h.2.2.2.2.2.2.1 z rank)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.route_rank_two_has_scc
#print axioms ILR.G2Jan01.W1.directional_shift_route
#print axioms ILR.G2Jan01.W1.acyclic_between_propagates
