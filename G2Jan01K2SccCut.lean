import G2Jan01K2SkeletonExterior

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

/-- Exact original physical path, with its last state removed. -/
theorem Trace.seen_split_end {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) :
    u::vertices p = (u::vertices p).dropLast++[w] := by
  induction h with
  | nil => rfl
  | @cons u v w c p he tail ih =>
    change u::v::vertices p = (u::v::vertices p).dropLast++[w]
    have e : (u::v::vertices p).dropLast=u::(v::vertices p).dropLast := rfl
    rw [e,List.cons_append]
    exact congrArg (List.cons u) ih

/-- First actual occurrence of a predicate, retaining the entire untouched route. -/
theorem Trace.first_hit {u w : Fin n} {p : List (Step n)} (h : Trace G u p w)
    (P : Fin n → Prop) (hit : ∃ v∈u::vertices p,P v) :
    ∃ x a b, p=a++b ∧ Trace G u a x ∧ Trace G x b w ∧ P x ∧
      (∀ v∈(u::vertices a).dropLast,¬P v) := by
  classical
  induction h with
  | nil u =>
    obtain ⟨x,hx,hp⟩ := hit
    simp [vertices] at hx
    subst x
    exact ⟨u,[],[],rfl,.nil _, .nil _, hp,by simp [vertices]⟩
  | @cons u v w c p he tail ih =>
    by_cases hu : P u
    · exact ⟨u,[],(c,v)::p,rfl,.nil _,.cons he tail,hu,by simp [vertices]⟩
    · obtain ⟨z,hz,hpz⟩ := hit
      change z∈u::v::vertices p at hz
      have ht : z∈v::vertices p := (List.mem_cons.mp hz).resolve_left (fun e => hu (e ▸ hpz))
      obtain ⟨x,a,b,eq,ha,hb,hp,pre⟩ := ih ⟨z,ht,hpz⟩
      refine ⟨x,(c,v)::a,b,by simp [eq],.cons he ha,hb,hp,?_⟩
      change ∀ z∈u::(v::vertices a).dropLast, ¬P z
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hu
      · exact pre z hz

/-- Last actual predicate occurrence. Every later destination fails P. -/
theorem Trace.last_hit {u w : Fin n} {p : List (Step n)} (h : Trace G u p w)
    (P : Fin n → Prop) (hit : ∃ v∈u::vertices p,P v) :
    ∃ x a b, p=a++b ∧ Trace G u a x ∧ Trace G x b w ∧ P x ∧
      (∀ v∈vertices b,¬P v) := by
  classical
  induction h with
  | nil u =>
    obtain ⟨x,hx,hp⟩ := hit
    simp [vertices] at hx
    subst x
    exact ⟨u,[],[],rfl,.nil _, .nil _, hp,by simp [vertices]⟩
  | @cons u v w c p he tail ih =>
    by_cases ht : ∃ z∈v::vertices p,P z
    · obtain ⟨x,a,b,eq,ha,hb,hp,suf⟩ := ih ht
      exact ⟨x,(c,v)::a,b,by simp [eq],.cons he ha,hb,hp,suf⟩
    · obtain ⟨z,hz,hp⟩ := hit
      change z∈u::v::vertices p at hz
      rcases List.mem_cons.mp hz with e|hz
      · subst z
        exact ⟨u,[],(c,v)::p,rfl,.nil _, .cons he tail,hp,
          fun z hz hzP => ht ⟨z,hz,hzP⟩⟩
      · exact False.elim (ht ⟨z,hz,hp⟩)

/-- Actual subpath between two vertices in a full SCC never leaves it. -/
theorem Trace.scc_inside {a u w : Fin n} {p : List (Step n)} (h : Trace G u p w)
    (hu : SameSCC G a u) (hw : SameSCC G a w) :
    ∀ v∈u::vertices p, SameSCC G a v := by
  intro v hv
  obtain ⟨l,r,_,hl,hr⟩ := h.split_at_vertex hv
  exact same_trans hu (trace_component_convex hl hr (same_trans (same_symm hu) hw))

theorem Trace.seen_append {u v w : Fin n} {p q : List (Step n)}
    (_h : Trace G u p v) (_hq : Trace G v q w) :
    u::vertices (p++q) = (u::vertices p)++vertices q := by
  simp [vertices_append]

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.Trace.seen_split_end
#print axioms ILR.G2Jan01.K2Skeleton.Trace.first_hit
#print axioms ILR.G2Jan01.K2Skeleton.Trace.last_hit
#print axioms ILR.G2Jan01.K2Skeleton.Trace.scc_inside

