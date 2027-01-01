import G2Jan01StrictLongCentralPadFinal

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse ILR.G2Jan01.K2Skeleton ILR.G2Jan01.W1 ILR.G2Jan01.Fiber
variable {d X m k : Nat} {G : Graph (cost d X+m)}

theorem tail_trace_length {u v : Fin k} {p : List (Step k)}
    (tr : Trace (redTail k) u p v) : u.val+p.length=v.val := by
  induction tr with
  | nil=>simp
  | @cons u z v c p e tr ih=>
    cases c
    · contradiction
    · have e' : u.val+1=z.val := of_decide_eq_true e
      simp
      omega

theorem vertices_lift (p : List (Step n)) :
    vertices (p.map (liftL k))=(vertices p).map (Fin.castAdd k) := by
  induction p with
  | nil=>rfl
  | cons h p ih=>simp [vertices,liftL] at *

theorem padded_circle_projection (pos : 0<k) (C : Circle (padded G pos)) :
    ∃ S : Circle G,C.root=S.root.castAdd k ∧ C.trace=S.trace.map (liftL k) := by
  rcases bridge_trace_cases C.simple.2.1 with ⟨l,r,p,el,er,eq,tr⟩|⟨l,r,p,el,er,eq,tr⟩|
    ⟨l,r,p,q,el,er,eq,tl,tr⟩
  · have he : l=r := by
      apply Fin.ext
      exact congrArg (fun z : Fin (cost d X+m+k)=>z.val) (el.symm.trans er)
    subst r
    have positive : 0<p.length := by
      have h := C.simple.1
      rw [eq,List.length_map] at h
      exact h
    have nd : (vertices p).Nodup := by
      have h := C.simple.2.2
      rw [eq,vertices_lift] at h
      exact List.Nodup.of_map _ h
    exact ⟨⟨l,p,positive,tr,nd⟩,el,eq⟩
  · have he : l=r := by
      apply Fin.ext
      have e := congrArg (fun z : Fin (cost d X+m+k)=>z.val) (el.symm.trans er)
      simp at e
      omega
    subst r
    have zero := tail_trace_length tr
    have positive := C.simple.1
    rw [eq,List.length_map] at positive
    omega
  · exact False.elim (left_right_ne l r (el.symm.trans er))

theorem liftLeftScc (pos : 0<k) {u v : Fin (cost d X+m)} (h : SameSCC G u v) :
    SameSCC (padded G pos) (u.castAdd k) (v.castAdd k) := by
  obtain ⟨⟨p,t⟩,⟨q,s⟩⟩ := h
  exact ⟨⟨_,lift_trace_left t⟩,⟨_,lift_trace_left s⟩⟩

def liftCircle (pos : 0<k) (S : Circle G) : Circle (padded G pos) where
  root := S.root.castAdd k
  trace := S.trace.map (liftL k)
  simple := by
    refine ⟨by simpa using S.simple.1,lift_trace_left S.simple.2.1,?_⟩
    rw [vertices_lift]
    exact List.Nodup.map (fun a b e=>Fin.ext (congrArg (fun z : Fin (cost d X+m+k)=>z.val) e)) S.simple.2.2

theorem liftCycleAt (pos : 0<k) {x : Fin (cost d X+m)} {S : Circle G} (h : CycleAt G x S) :
    CycleAt (padded G pos) (x.castAdd k) (liftCircle pos S) := by
  intro v hv
  change v∈vertices (S.trace.map (liftL k)) at hv
  rw [vertices_lift] at hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  exact (component_mem _ _).mpr (liftLeftScc pos ((component_mem _ _).mp (h z hz)))

theorem liftRankTwo (pos : 0<k) {x : Fin (cost d X+m)} (h : RankTwo G x) :
    RankTwo (padded G pos) (x.castAdd k) := by
  obtain ⟨S,T,hS,hT,det⟩ := h
  refine ⟨liftCircle pos S,liftCircle pos T,liftCycleAt pos hS,liftCycleAt pos hT,?_⟩
  simpa [liftCircle,circleVector,red_liftL,blue_liftL] using det

theorem cycleAt_root_same {n : Nat} {J : Graph n} {x : Fin n} {S : Circle J} (h : CycleAt J x S) :
    SameSCC J x S.root := by
  cases e : S.trace with
  | nil=>
    have hp := S.simple.1
    simp [e] at hp
  | cons u p=>
    have m : u.2∈vertices S.trace := by simp [e,vertices]
    exact same_trans ((component_mem _ _).mp (h u.2 m)) (same_symm (circle_state_same S _ m))

/-- The actual appended red chain is acyclic; all true cyclic SCCs in the
right group still have their original rank-two generators, and any
remaining rank-one cycles have equal color counts. Thus *the same* paper
ClassA predicate survives physical padding, with no new hypothesis. -/
theorem padded_classA (hd : 3≤d) (C : CentralExtension G) (outside : OutsideRankTwo G) (pos : 0<k) :
    W1.ClassA (padded G pos) := by
  intro x y p tr ns nrx nry between S T cS cT
  obtain ⟨S',sRoot,sTrace⟩ := padded_circle_projection pos S
  obtain ⟨T',tRoot,tTrace⟩ := padded_circle_projection pos T
  have hs : S'.root.val<cost d X := by
    by_contra! h
    have rank := outside S'.root S' ((cycle_mem_component S').2) h
    have lift := liftRankTwo pos rank
    rw [←sRoot] at lift
    exact nrx (rankTwo_same (same_symm (cycleAt_root_same cS)) lift)
  have ht : T'.root.val<cost d X := by
    by_contra! h
    have rank := outside T'.root T' ((cycle_mem_component T').2) h
    have lift := liftRankTwo pos rank
    rw [←tRoot] at lift
    exact nry (rankTwo_same (same_symm (cycleAt_root_same cT)) lift)
  have bs := left_circle_balanced hd C S' hs
  have bt := left_circle_balanced hd C T' ht
  unfold circleVector detN
  rw [sTrace,tTrace,red_liftL,blue_liftL,red_liftL,blue_liftL]
  simp [Fiber.height,Fiber.inc,bs,bt]

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_circle_projection
#print axioms ILR.G2Jan01.Strict.LongCentral.liftRankTwo
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_classA

