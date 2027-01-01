import Lean

/-! Loop erasure for two colors on a finite lifted state space.
Retains the two endpoints, and never increases either of the two counts. -/
namespace ILR.LabelTrace

variable {α : Type} {R B : α → α → Prop} {s v u : α} {i j : Nat} {L : List α}

/-- The list records the vertices in reverse order, including both endpoints. -/
inductive Trace (R B : α → α → Prop) (s : α) : Nat → Nat → α → List α → Prop where
  | start : Trace R B s 0 0 s [s]
  | red {i j u v L} : Trace R B s i j u L → R u v → Trace R B s (i+1) j v (v::L)
  | blue {i j u v L} : Trace R B s i j u L → B u v → Trace R B s i (j+1) v (v::L)

theorem Trace.length (t : Trace R B s i j v L) : L.length = i + j + 1 := by
  induction t with
  | start => rfl
  | red _ _ ih =>
    rw [List.length_cons, ih]
    omega
  | blue _ _ ih =>
    rw [List.length_cons, ih]
    omega

theorem Trace.cut (t : Trace R B s i j v L) (nd : L.Nodup) (h : u ∈ L) :
    ∃ a b K, Trace R B s a b u K ∧ K.Nodup ∧ a ≤ i ∧ b ≤ j := by
  induction t with
  | start =>
    have eq : u = s := by simpa only [List.mem_singleton] using h
    subst u
    exact ⟨0,0,_,.start,nd,by omega,by omega⟩
  | red t e ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst u
      exact ⟨_,_,_,.red t e,nd,by omega,by omega⟩
    · obtain ⟨a,b,K,w,nt,hai,hbj⟩ := ih (List.nodup_cons.mp nd).2 mem
      exact ⟨a,b,K,w,nt,by omega,by omega⟩
  | blue t e ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst u
      exact ⟨_,_,_,.blue t e,nd,by omega,by omega⟩
    · obtain ⟨a,b,K,w,nt,hai,hbj⟩ := ih (List.nodup_cons.mp nd).2 mem
      exact ⟨a,b,K,w,nt,by omega,by omega⟩

theorem Trace.eraseLoops [DecidableEq α] (t : Trace R B s i j v L) :
    ∃ a b K, Trace R B s a b v K ∧ K.Nodup ∧ a ≤ i ∧ b ≤ j := by
  induction t with
  | start =>
    exact ⟨0,0,_,.start,by simp,by omega,by omega⟩
  | @red i j u v L t e ih =>
    obtain ⟨a,b,K,w,nt,hai,hbj⟩ := ih
    by_cases h : v ∈ K
    · obtain ⟨a',b',K',w',nt',ha,hb⟩ := w.cut nt h
      exact ⟨a',b',K',w',nt',by omega,by omega⟩
    · exact ⟨a+1,b,_,.red w e,List.nodup_cons.mpr ⟨h,nt⟩,by omega,by omega⟩
  | @blue i j u v L t e ih =>
    obtain ⟨a,b,K,w,nt,hai,hbj⟩ := ih
    by_cases h : v ∈ K
    · obtain ⟨a',b',K',w',nt',ha,hb⟩ := w.cut nt h
      exact ⟨a',b',K',w',nt',by omega,by omega⟩
    · exact ⟨a,b+1,_,.blue w e,List.nodup_cons.mpr ⟨h,nt⟩,by omega,by omega⟩

private theorem length_le_of_subset [DecidableEq α] {L K : List α}
    (hn : L.Nodup) (h : L ⊆ K) : L.length ≤ K.length := by
  induction L generalizing K with
  | nil => simp
  | cons u L ih =>
    obtain ⟨notIn, nd⟩ := List.nodup_cons.mp hn
    have mem := h List.mem_cons_self
    have sub : L ⊆ K.erase u := by
      intro v hv
      have ne : v ≠ u := by intro eq; subst v; contradiction
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ hv))
    have shorter := ih nd sub
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at shorter
    rw [List.length_cons]
    omega

theorem Trace.bounded [DecidableEq α] (t : Trace R B s i j v L)
    (K : List α) (all : ∀ z, z ∈ K) :
    ∃ a b M, Trace R B s a b v M ∧ a ≤ i ∧ b ≤ j ∧ a+b+1 ≤ K.length := by
  obtain ⟨a,b,M,w,nd,ha,hb⟩ := t.eraseLoops
  have size := length_le_of_subset nd (fun z _ => all z)
  rw [w.length] at size
  exact ⟨a,b,M,w,ha,hb,size⟩

end ILR.LabelTrace

#print axioms ILR.LabelTrace.Trace.bounded
