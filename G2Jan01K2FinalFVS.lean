import G2Jan01K2FinalGlobal

namespace ILR.G2Jan01

open K2Skeleton

/-- Original finite feedback vertex set: hits every actual simple directed
cycle, ignoring color only in the vertex set, not in its real edges. -/
def FeedbackAtMostTwo (G : Graph n) : Prop :=
  ∃ S : Finset (Fin n), S.card≤2 ∧ ∀ u p, SimpleCycle G u p →
    ∃ z, z∈S ∧ z∈vertices p

/-- Equivalent implication from the literal vertex-deleted graph view:
there is no nonempty closed real colored trace lying entirely outside S. -/
theorem feedback_from_deleted_acyclic (G : Graph n) (S : Finset (Fin n))
    (size : S.card≤2)
    (acyclic : ∀ u p, Trace G u p u → 0<p.length →
       (∀ z∈u::vertices p, z∉S) → False) :
    FeedbackAtMostTwo G := by
  classical
  refine ⟨S,size,?_⟩
  intro u p cy
  by_contra! no
  have rootIn := Trace.end_in_dest cy.2.1 cy.1
  have av : ∀ z∈u::vertices p, z∉S := by
    intro z hz inS
    rcases List.mem_cons.mp hz with eq|mem
    · subst z; exact no u inS rootIn
    · exact no z inS mem
  exact acyclic u p cy.2.1 cy.1 av

theorem packing_two_from_feedback (G : Graph n) (fvs : FeedbackAtMostTwo G) :
    PackingAtMostTwo G := by
  obtain ⟨S,size,hits⟩ := fvs
  intro u v w p q r hp hq hr
  obtain ⟨a,ha,pa⟩ := hits u p hp
  obtain ⟨b,hb,qb⟩ := hits v q hq
  obtain ⟨c,hc,rc⟩ := hits w r hr
  by_cases ab : a=b
  · left; subst b; exact ⟨a,pa,qb⟩
  · by_cases ac : a=c
    · right; left; subst c; exact ⟨a,pa,rc⟩
    · by_cases bc : b=c
      · right; right; subst c; exact ⟨b,qb,rc⟩
      · have nd : ([a,b,c]:List (Fin n)).Nodup := by
          simp [List.nodup_cons,ab,ac,bc]
        have sub : ∀ z∈([a,b,c]:List (Fin n)), z∈S := by
          intro z hz
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with e|e|e <;> subst z <;> assumption
        have cnt := noDup_card_region nd sub
        simp at cnt
        omega

theorem fvs_two_same_channel_cubic (G : Graph n) (U : InputSupport n)
    (fvs : FeedbackAtMostTwo G) (i j : Nat) (w : Fin n)
    (iso : IsPoint (inputSet G U i j) w) :
    ∃ r b : Nat, 0<r+b ∧ r+b≤cubicCap n ∧ IsPoint (inputSet G U r b) w :=
  packing_two_same_channel_cubic G U (packing_two_from_feedback G fvs) i j w iso

theorem fvs_two_locally_reachable_cubic (G : Graph n) (U : Inputs n m) (np : 0<n)
    (fvs : FeedbackAtMostTwo G) (h : LocallyReachable G U) :
    IsReachableIn G U (cubicCap n) :=
  packing_two_locally_reachable_cubic G U np (packing_two_from_feedback G fvs) h

theorem deleted_acyclic_two_locally_reachable_cubic (G : Graph n) (U : Inputs n m) (np : 0<n)
    (S : Finset (Fin n)) (size : S.card≤2)
    (acyclic : ∀ u p, Trace G u p u → 0<p.length →
       (∀ z∈u::vertices p, z∉S) → False)
    (h : LocallyReachable G U) :
    IsReachableIn G U (cubicCap n) :=
  fvs_two_locally_reachable_cubic G U np (feedback_from_deleted_acyclic G S size acyclic) h

end ILR.G2Jan01
#print axioms ILR.G2Jan01.feedback_from_deleted_acyclic
#print axioms ILR.G2Jan01.packing_two_from_feedback
#print axioms ILR.G2Jan01.fvs_two_same_channel_cubic
#print axioms ILR.G2Jan01.fvs_two_locally_reachable_cubic
#print axioms ILR.G2Jan01.deleted_acyclic_two_locally_reachable_cubic
