import G2Jan01StrictInjectThetaLate
import G2Jan01W1LongClockClassA

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton

/-- Recoloring the two original theta paths does not alter even one
underlying undirected edge, so the existing convex-perimeter certificate
transfers to the exact actual injected theta graph. -/
theorem new_theta_arc_union (S : InjectThetaSpec) (u v : Fin S.N) :
    (S.graph.red u v=true ∨ S.graph.blue u v=true) ↔
    (S.old.component.graph.red u v=true ∨ S.old.component.graph.blue u v=true) := by
  have hw := v.isLt; have hu:=u.isLt
  have hr:=S.bigR;have hb:=S.bigB;have ha:=S.smallRA
  change (_ ∨ _) ↔ ((literalTheta S.a S.b S.r).red u v=true ∨ (literalTheta S.a S.b S.r).blue u v=true)
  simp [InjectThetaSpec.graph,literalTheta,InjectThetaSpec.N,thetaN] at *
  omega

theorem new_theta_undir_same (S : InjectThetaSpec) (u v : Fin S.N) :
    UndirEdge S.graph u v ↔ UndirEdge S.old.component.graph u v := by
  have h := new_theta_arc_union S u v
  have g := new_theta_arc_union S v u
  unfold UndirEdge
  tauto

def newThetaFan (S : InjectThetaSpec) : FanPath S.graph where
  key := (thetaFan S.old).key
  inj := (thetaFan S.old).inj
  bound := (thetaFan S.old).bound
  edge u v e := (thetaFan S.old).edge u v ((new_theta_undir_same S u v).1 e)

theorem new_theta_polygon (S : InjectThetaSpec) : OuterPolygonCertified S.graph :=
  ⟨fan_polygon (newThetaFan S)⟩

theorem new_theta_width_two (S : InjectThetaSpec) : WidthTwoCertified S.graph := by
  have p : 0<S.N := by have := S.bigB;have := S.bigR;unfold InjectThetaSpec.N thetaN;omega
  let F := newThetaFan S
  exact ⟨fanCertificate F p,fan_vertex_cover F,fan_edge_cover F⟩

theorem new_theta_restrained (S : InjectThetaSpec) : Restrained S.graph := by
  have hr:=S.bigR;have hb:=S.bigB;have ha:=S.smallRA
  have ns : S.N=S.a+S.b+S.r-1 := rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w e f
    apply Fin.ext
    simp [InjectThetaSpec.graph] at e f
    omega
  · intro v u w e f
    apply Fin.ext
    simp [InjectThetaSpec.graph] at e f
    omega
  · intro u v w e f
    apply Fin.ext
    simp [InjectThetaSpec.graph] at e f
    omega
  · intro v u w e f
    apply Fin.ext
    simp [InjectThetaSpec.graph] at e f
    omega
  · intro v iR iB oR oB ir ib er eb
    simp [InjectThetaSpec.graph] at ir ib er eb
    omega

theorem new_theta_same_scc (S : InjectThetaSpec) (u v : Fin S.N) :
    SameSCC S.graph u v := by
  obtain ⟨pu,tu,_⟩ := inject_theta_to_root S u
  obtain ⟨pv,tv,_⟩ := inject_theta_from_root S v
  obtain ⟨qu,tu',_⟩ := inject_theta_from_root S u
  obtain ⟨qv,tv',_⟩ := inject_theta_to_root S v
  exact ⟨⟨pu++pv,tu.append tv⟩,⟨qv++qu,tv'.append tu'⟩⟩

theorem new_theta_weak (S : InjectThetaSpec) : WeaklyConnected S.graph := by
  intro u v
  obtain ⟨p,tr⟩ := (new_theta_same_scc S u v).1
  exact trace_weak tr

theorem new_theta_classA (S : InjectThetaSpec) : ClassA S.graph := by
  intro u v p tr no x y z C D hc hd
  exact False.elim (no (new_theta_same_scc S u v))

/-- Every state edge except the two returning to o strictly advances its
real numerical label, hence every nonempty directed cycle meets o. -/
theorem new_theta_edge_advance (S : InjectThetaSpec) (c : Bool) (u v : Fin S.N)
    (e : edge S.graph c u v=true) (v0 : v.val≠0) : u.val<v.val := by
  have ha:=S.smallRA; have hr:=S.bigR
  cases c <;> simp [edge,InjectThetaSpec.graph] at e <;> omega

theorem new_theta_trace_advance (S : InjectThetaSpec) {u v : Fin S.N} {p : List (Step S.N)}
    (tr : Trace S.graph u p v) (avoid : ∀ z∈vertices p,z.val≠0) :
    u.val+p.length≤v.val := by
  induction tr with
  | nil=>simp
  | @cons u w v c p e tr ih =>
    have adv := new_theta_edge_advance S c u w e (avoid _ (by simp [vertices]))
    have h := ih (fun z hz=>avoid z (by simpa only [vertices,List.map_cons] using List.mem_cons_of_mem w hz))
    simp only [List.length_cons]
    omega

theorem every_theta_cycle_hits_root (S : InjectThetaSpec) (C : Circle S.graph) :
    S.root∈vertices C.trace := by
  by_contra no
  have av : ∀ z∈vertices C.trace,z.val≠0 := by
    intro z hz e
    have Z : z=S.root := Fin.ext e
    exact no (Z ▸ hz)
  have adv := new_theta_trace_advance S C.simple.2.1 av
  have pos := C.simple.1
  omega

theorem new_theta_feedback (S : InjectThetaSpec) : FeedbackBound S.graph 1 := by
  refine ⟨{S.root},by simp,?_⟩
  intro u p simple
  exact ⟨S.root,by simp,every_theta_cycle_hits_root S ⟨u,p,simple⟩⟩

theorem new_theta_packing (S : InjectThetaSpec) : PackingBound S.graph 1 :=
  feedback_packing S.graph 1 (new_theta_feedback S)

theorem new_theta_cyclic (S : InjectThetaSpec) : Cyclic S.graph S.root := by
  obtain ⟨p,t,r,b⟩ := inject_theta_short_lap S
  have cnt := counts_length p
  have closed : HasClosed S.graph S.root := ⟨p,t,by omega⟩
  obtain ⟨C,sc⟩ := hasClosed_circle_component closed
  exact ⟨C,fun z hz=>(component_mem _ _).2 (new_theta_same_scc S S.root z)⟩

theorem new_theta_rank_two (S : InjectThetaSpec) : RankTwo S.graph S.root := by
  by_contra no
  have h := rankOne_closed_walk (new_theta_cyclic S) no
  obtain ⟨p,tp,rp,bp⟩ := inject_theta_short_lap S
  obtain ⟨q,tq,rq,bq⟩ := inject_theta_long_lap S
  have C1 := trace_as_walk tp
  have C2 := trace_as_walk tq
  rw [rp,bp] at C1
  rw [rq,bq] at C2
  have refl : LongClock.Reach S.graph S.root S.root := ⟨0,0,Walk.start (by simp [single])⟩
  have eq := h.2 S.root refl refl S.a 1 S.r S.b C1 C2
  have aa := S.smallRA; have hb := S.bigB; have hr := S.bigR
  have a1 : S.a≤S.a*S.b := by
    have e:=Nat.mul_le_mul_left S.a (show 1≤S.b by omega)
    simpa using e
  simp at eq
  omega

/-- This exact original graph supplies an actual rank-two cyclic SCC,
packing at most one and a feedback singleton. The physical entry U2
has a spare blue in-port and no blue out-port. -/
theorem new_entry_blue_slot (S : InjectThetaSpec) :
    (∀ z,S.graph.blue z S.entry=false) ∧ (∀ z,S.graph.blue S.entry z=false) := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  constructor <;> intro z
  · simp [InjectThetaSpec.graph,InjectThetaSpec.entry,InjectThetaSpec.N,thetaN]
    omega
  · simp [InjectThetaSpec.graph,InjectThetaSpec.entry,InjectThetaSpec.N,thetaN]
    omega

theorem new_theta_strict_graph (S : InjectThetaSpec) : StrictGraphCertified S.graph := by
  have g := (restrained_iff_numeric S.graph).1 (new_theta_restrained S)
  exact ⟨⟨new_theta_classA S,new_theta_weak S,g.1,g.2⟩,new_theta_polygon S,new_theta_width_two S⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.new_theta_undir_same
#print axioms ILR.G2Jan01.Strict.new_theta_restrained
#print axioms ILR.G2Jan01.Strict.new_theta_packing
#print axioms ILR.G2Jan01.Strict.new_theta_feedback
#print axioms ILR.G2Jan01.Strict.new_theta_rank_two
#print axioms ILR.G2Jan01.Strict.new_entry_blue_slot
#print axioms ILR.G2Jan01.Strict.new_theta_strict_graph

