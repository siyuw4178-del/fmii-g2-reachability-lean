
import G2Jan01PinnedPrunedRouting

namespace ILR.G2Pinned.Design
variable (J : Design)

def owns (q : Fin J.q) : J.Payload → Bool
  | .flower i _ => decide (i=q)
  | _ => false

theorem owns_iff (q : Fin J.q) (e : J.Payload) :
    J.owns q e = true ↔ ∃ v : J.Flower q, e=.flower q v := by
  constructor
  · intro h
    cases e <;> simp [owns] at h
    case flower i f =>
      subst i
      exact ⟨f,rfl⟩
  · rintro ⟨v,rfl⟩
    simp [owns]

theorem redFlower_other (i q : Fin J.q) (hn : i≠q) :
    ((J.redFlowerRuns i).filter (fun C => J.owns q C.head))=[] := by
  unfold redFlowerRuns
  split <;> simp [owns,flowerRedRun,Run.head,hn]

theorem blueFlower_other (i q : Fin J.q) (hn : i≠q) :
    ((J.blueFlowerRuns i).filter (fun C => J.owns q C.head))=[] := by
  simp [blueFlowerRuns,owns,flowerBlueRun,Run.head,hn]

theorem redMask_filter_none (q : Fin J.q) (l : List (Fin (3+2*J.T))) :
    ((l.filterMap J.redMask?).filter (fun C => J.owns q C.head))=[] := by
  apply List.filter_eq_nil_iff.2
  intro C hC
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hC
  unfold redMask? at he
  split at he
  · have e := Option.some.inj he
    subst C
    simp [owns,maskRedRun,Run.head]
  · cases he

theorem blueMask_filter_none (q : Fin J.q) (l : List (Fin (3+2*J.T))) :
    ((l.filterMap J.blueMask?).filter (fun C => J.owns q C.head))=[] := by
  apply List.filter_eq_nil_iff.2
  intro C hC
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hC
  unfold blueMask? at he
  split at he
  · cases he
  · have e := Option.some.inj he
    subst C
    simp [owns,maskBlueRun,Run.head]

theorem flatMap_single_bound {U V : Type} [DecidableEq U] (q : U) (f : U → List V)
    (l : List U) (hn : l.Nodup) (hf : ∀ i, i≠q → f i=[]) :
    (l.flatMap f).length≤(f q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have notmem := (List.nodup_cons.mp hn).1
    have nd := (List.nodup_cons.mp hn).2
    simp only [List.flatMap_cons,List.length_append]
    by_cases h : a=q
    · subst a
      have zero : l.flatMap f=[] := List.flatMap_eq_nil_iff.2
        (fun i hi => hf i (fun e => notmem (e ▸ hi)))
      rw [zero]
      simp
    · rw [hf a h]
      simpa using ih nd

theorem redRaw_owner_count (q : Fin J.q) :
    (J.redRaw.filter (fun C => J.owns q C.head)).length≤3 := by
  unfold redRaw
  rw [List.filter_append,J.redMask_filter_none,List.append_nil,List.filter_flatMap]
  have h := flatMap_single_bound q (fun i => (J.redFlowerRuns i).filter (fun C => J.owns q C.head))
    (List.finRange J.q) (List.nodup_finRange _) (fun i h => J.redFlower_other i q h)
  apply h.trans
  apply (List.length_filter_le _ _).trans
  unfold redFlowerRuns
  split <;> simp

theorem blueRaw_owner_count (q : Fin J.q) :
    (J.blueRaw.filter (fun C => J.owns q C.head)).length≤2 := by
  unfold blueRaw
  rw [List.filter_append,J.blueMask_filter_none,List.append_nil,List.filter_flatMap]
  have h := flatMap_single_bound q (fun i => (J.blueFlowerRuns i).filter (fun C => J.owns q C.head))
    (List.finRange J.q) (List.nodup_finRange _) (fun i h => J.blueFlower_other i q h)
  exact h.trans ((List.length_filter_le _ _).trans (by simp [blueFlowerRuns]))

theorem filter_index_length {U : Type} (xs : List U) (test : U → Bool) :
    ((List.finRange xs.length).filter (fun i => test (xs.get i))).length =
      (xs.filter test).length := by
  have hi : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [List.getElem_finRange]
  calc
    _ = ((List.finRange xs.length).map xs.get |>.filter test).length := by rw [List.filter_map,List.length_map]; rfl
    _ = _ := by rw [hi]

def rPorts (q : Fin J.q) : List (Fin (J.place 0 0).mr) :=
    (List.finRange (J.place 0 0).mr).filter (fun i => J.owns q ((J.place 0 0).reds i).head)
def bPorts (q : Fin J.q) : List (Fin (J.place 0 0).mb) :=
    (List.finRange (J.place 0 0).mb).filter (fun i => J.owns q ((J.place 0 0).blues i).head)

theorem rPorts_count (q : Fin J.q) : (J.rPorts q).length≤3 := by
  change ((List.finRange (decreasing J.redRaw).length).filter
    (fun i => J.owns q ((decreasing J.redRaw).get i).head)).length≤3
  rw [filter_index_length (decreasing J.redRaw) (fun C => J.owns q C.head)]
  have he := (List.mergeSort_perm J.redRaw (fun x y => decide (y.len≤x.len))).countP_eq (fun C => J.owns q C.head)
  simp only [List.countP_eq_length_filter] at he
  exact (he.symm ▸ J.redRaw_owner_count q)

theorem bPorts_count (q : Fin J.q) : (J.bPorts q).length≤2 := by
  change ((List.finRange (decreasing J.blueRaw).length).filter
    (fun i => J.owns q ((decreasing J.blueRaw).get i).head)).length≤2
  rw [filter_index_length (decreasing J.blueRaw) (fun C => J.owns q C.head)]
  have he := (List.mergeSort_perm J.blueRaw (fun x y => decide (y.len≤x.len))).countP_eq (fun C => J.owns q C.head)
  simp only [List.countP_eq_length_filter] at he
  exact (he.symm ▸ J.blueRaw_owner_count q)

end ILR.G2Pinned.Design

#print axioms ILR.G2Pinned.Design.rPorts_count
#print axioms ILR.G2Pinned.Design.bPorts_count

