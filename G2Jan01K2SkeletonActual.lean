
import G2Jan01K2SkeletonPick

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n} {u w : Fin n}

theorem splice_once {p : List (Step n)} {C : Circle G} {z : Fin n}
    (hp : Trace G u p w) (hz : z∈u::vertices p) (hc : z∈vertices C.trace) :
    ∃ p', Trace G u p' w ∧
      (∀ v, v∈u::vertices p' ↔ v∈u::vertices p ∨ v∈vertices C.trace) ∧
      redCount p' = redCount p+redCount C.trace ∧
      blueCount p' = blueCount p+blueCount C.trace ∧
      (edges u p').Perm (edges u p++edges C.root C.trace) := by
  obtain ⟨pre,suf,eqp,hpre,hsuf⟩ := hp.split_at_vertex hz
  obtain ⟨cl,cr,eqc,_,hcl,hcr⟩ := C.simple.2.1.split_at_destination hc
  let rot := cr++cl
  let p' := pre++rot++suf
  refine ⟨p', (hpre.append (hcr.append hcl)).append hsuf,?_,?_,?_,?_⟩
  · intro v
    simp [p',rot,eqp,eqc,vertices_append,List.mem_cons,List.mem_append]
    tauto
  · simp only [p',rot,eqp,eqc,redCount_append]; omega
  · simp only [p',rot,eqp,eqc,blueCount_append]; omega
  · have ep : edges u p = edges u pre++edges z suf := by rw [eqp,Trace.edges_append hpre]
    have ec : edges C.root C.trace = edges C.root cl++edges z cr := by rw [eqc,Trace.edges_append hcl]
    have er : edges z rot = edges z cr++edges C.root cl := Trace.edges_append hcr cl
    have e' : edges u p'=edges u pre++edges z rot++edges z suf := by
      unfold p'
      rw [List.append_assoc,Trace.edges_append hpre,Trace.edges_append (hcr.append hcl)]
      simp [List.append_assoc,rot]
    rw [e',ep]
    have move : (edges u pre++edges z rot++edges z suf).Perm
      ((edges u pre++edges z suf)++edges z rot) := by
      simpa only [List.append_assoc] using
        (List.Perm.append_left (edges u pre) (List.perm_append_comm :
          (edges z rot++edges z suf).Perm (edges z suf++edges z rot)))
    exact move.trans (List.Perm.append_left _ (by rw [er,ec]; exact List.perm_append_comm))

theorem realize_buildable {p : List (Step n)} {L : List (Circle G)}
    (base : Trace G u p w) (h : Buildable u p L) :
    ∃ q, Trace G u q w ∧ (∀ v, v∈u::vertices q↔Seen u p L v) ∧
      redCount q=redCount p+rSum L ∧ blueCount q=blueCount p+bSum L ∧
      (edges u q).Perm (edges u p++edgeFamily L) := by
  induction h with
  | nil => exact ⟨p,base,by intro v; simp [Seen],by simp [rSum],by simp [bSum],by simp [edgeFamily]⟩
  | @snoc L C old join ih =>
    obtain ⟨q,hq,sq,rq,bq,eq⟩ := ih
    have meet : ∃ z, z∈u::vertices q ∧ z∈vertices C.trace := by
      rcases join with ⟨z,hz,hc⟩ | ⟨D,hD,z,hz,hc⟩
      · exact ⟨z,(sq z).2 (Or.inl hz),hc⟩
      · exact ⟨z,(sq z).2 (Or.inr ⟨D,hD,hz⟩),hc⟩
    obtain ⟨z,hz,hc⟩ := meet
    obtain ⟨s,hs,ss,rs,bs,es⟩ := splice_once hq hz hc
    refine ⟨s,hs,?_,?_,?_,?_⟩
    · intro v
      rw [ss,sq]
      constructor
      · rintro ((hp | ⟨D,hD,hv⟩) | hv)
        · exact Or.inl hp
        · exact Or.inr ⟨D,List.mem_append_left _ hD,hv⟩
        · exact Or.inr ⟨C,by simp,hv⟩
      · rintro (hp | ⟨D,hD,hv⟩)
        · exact Or.inl (Or.inl hp)
        · rcases List.mem_append.mp hD with hD' | eD
          · exact Or.inl (Or.inr ⟨D,hD',hv⟩)
          · have e : D=C := by simpa using eD
            subst D
            exact Or.inr hv
    · rw [rSum_append]
      simp [rSum] at rq ⊢
      omega
    · rw [bSum_append]
      simp [bSum] at bq ⊢
      omega
    · unfold edgeFamily
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact es.trans (by simpa only [List.append_assoc,edgeFamily] using eq.append_right (edges C.root C.trace))

theorem perm_remaining {U : Type} [DecidableEq U] (selected all : List U)
    (nd : selected.Nodup) (sub : selected⊆all) :
    ∃ rem, all.Perm (selected++rem) := by
  induction selected generalizing all with
  | nil => exact ⟨all,by simp⟩
  | cons a as ih =>
    have ha : a∈all := sub (by simp)
    have ndt := (List.nodup_cons.mp nd).2
    have no := (List.nodup_cons.mp nd).1
    have subt : as⊆all.erase a := by
      intro x hx
      have hne : x≠a := fun h => no (h ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (sub (List.mem_cons_of_mem a hx))
    obtain ⟨rem,hrem⟩ := ih (all.erase a) ndt subt
    exact ⟨rem,(List.perm_cons_erase ha).trans (List.Perm.cons a hrem)⟩

theorem sum_perm {l r : List Nat} (h : l.Perm r) : l.sum=r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem rSum_perm {l r : List (Circle G)} (h : l.Perm r) : rSum l=rSum r :=
  sum_perm (h.map (fun C => redCount C.trace))
theorem bSum_perm {l r : List (Circle G)} (h : l.Perm r) : bSum l=bSum r :=
  sum_perm (h.map (fun C => blueCount C.trace))

theorem family_cost (L : List (Circle G)) : rSum L+bSum L≤n*L.length := by
  induction L with
  | nil => simp [rSum,bSum]
  | cons C L ih =>
    have hc := C.simple.length_le
    have e := counts_length C.trace
    simp only [rSum,bSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [List.length_cons,Nat.mul_succ]
    omega

structure ShortSkeleton {p : List (Step n)} (D : Decomposition G u w p) (anchor : Circle G) where
  skeleton : List (Step n)
  kept : List (Circle G)
  rest : List (Circle G)
  actual : Trace G u skeleton w
  short : skeleton.length+1≤6*n
  exactR : redCount p=redCount skeleton+rSum rest
  exactB : blueCount p=blueCount skeleton+bSum rest
  originalInstances : D.circles.Perm (kept++rest)
  edgeFlow : (edges u p).Perm (edges u skeleton++edgeFamily rest)
  anchorVisited : ∀ v∈vertices anchor.trace, v∈u::vertices skeleton
  allRemaindersMeet : ∀ C∈rest, ∃ v∈vertices C.trace, v∈u::vertices skeleton

/-- W2b §4.1 endpoint-preserving true short skeleton. Its nonnegative
remaining circle instances are exactly those removed from the original
edge-flow; no restriction on competitors' edges is made. -/
theorem short_skeleton {p : List (Step n)} (D : Decomposition G u w p)
    (pack : PackingAtMostTwo G) (anchor : Circle G) (ha : anchor∈D.circles) :
    Nonempty (ShortSkeleton D anchor) := by
  classical
  obtain ⟨P,nd⟩ := short_pick_distinct D.linked pack anchor ha
  obtain ⟨s,hs,hSeen,hR,hB,hEdge⟩ := realize_buildable D.baseTrace P.connected
  obtain ⟨rem,perm⟩ := perm_remaining P.nodes D.circles nd P.subset
  have hBudget := base_budget D
  have hcost := family_cost P.nodes
  have hTotal := counts_length s
  have hBase := counts_length D.base
  have upper := Nat.mul_le_mul_left n P.few
  have hRed := D.exactRed
  have hBlue := D.exactBlue
  rw [rSum_perm perm,rSum_append] at hRed
  rw [bSum_perm perm,bSum_append] at hBlue
  refine ⟨⟨s,P.nodes,rem,hs,by omega,by omega,by omega,perm,?_,?_,?_⟩⟩
  · have hfull := D.edgeFlow
    have hperm := perm.flatMap_right (fun C => edges C.root C.trace)
    have h' : (edgeFamily D.circles).Perm (edgeFamily P.nodes++edgeFamily rem) := by
      simpa [edgeFamily,List.flatMap_append] using hperm
    have joinEdges : (edges u p).Perm ((edges u D.base++edgeFamily P.nodes)++edgeFamily rem) :=
      hfull.trans (by simpa only [List.append_assoc] using h'.append_left (edges u D.base))
    exact joinEdges.trans (hEdge.symm.append_right (edgeFamily rem))
  · intro v hv
    exact (hSeen v).2 (Or.inr ⟨anchor,P.hasAnchor,hv⟩)
  · intro C hC
    have full : C∈D.circles := perm.mem_iff.mpr (List.mem_append_right _ hC)
    obtain ⟨A,hA,z,hz,hzc⟩ := P.dominates C full
    exact ⟨z,hzc,(hSeen z).2 (Or.inr ⟨A,hA,hz⟩)⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.splice_once
#print axioms ILR.G2Jan01.K2Skeleton.realize_buildable
#print axioms ILR.G2Jan01.K2Skeleton.short_skeleton

