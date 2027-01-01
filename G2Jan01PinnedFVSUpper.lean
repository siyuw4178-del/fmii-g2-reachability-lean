
import G2Jan01PinnedCycleStructure
import G2Jan01Trace
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card

namespace ILR.G2Pinned.Design.Routing
variable {J : Design} (S : J.Routing)

/- Genuine original directed-cycle and feedback-vertex definitions, using
the existing G2Jan01.Trace.SimpleCycle on the original ILR.Graph. -/
def markV (i : Option (Fin J.q)) : S.V :=
  match i with
  | none => .core .c0
  | some j => .core (.flower j .hub)

theorem markV_inj : Function.Injective (S.markV) := by
  intro i j he
  cases i <;> cases j <;> simp [markV] at he ⊢
  exact he.1

def unmarked : S.V → Prop
  | .core .c0 | .core (.flower _ .hub) => False
  | _ => True

theorem marks_iff (v : S.V) : (¬ S.unmarked v) ↔ ∃ i, S.markV i=v := by
  cases v <;> try (simp [unmarked]; rintro i h; cases i <;> cases h)
  case core w =>
    cases w <;> try (simp [unmarked]; rintro i h; cases i <;> cases h)
    case c0 => exact ⟨fun _ => ⟨none,rfl⟩,fun _ h => h⟩
    case flower i e =>
      cases e with
      | hub => exact ⟨fun _ => ⟨some i,rfl⟩,fun _ h => h⟩
      | u j => simp [unmarked]; rintro c h; cases c <;> cases h
      | v j => simp [unmarked]; rintro c h; cases c <;> cases h

def interiorLevel : J.Payload → Nat
  | .c0 | .c1 | .target => 0
  | .feed i => i.val
  | .mask i => i.val
  | .flower _ .hub => 0
  | .flower _ (.u i) => J.A+i.val+1
  | .flower _ (.v i) => J.A+i.val+1

def avoidLevel : S.V → Nat
  | .root => 0
  | .redSpine i => i.val+1
  | .blueSpine i => i.val+1
  | .core w => S.nr+S.nb+1+interiorLevel w

theorem red_increases_away {v w : S.V} (h : S.layout.Red v w)
    (hv : S.unmarked v) (hw : S.unmarked w) : S.avoidLevel v<S.avoidLevel w := by
  cases h with
  | begin _ => simp [avoidLevel]
  | along e => simp [avoidLevel]; omega
  | @exit i w p => simp [avoidLevel]; have := i.isLt; omega
  | stay h =>
    cases h
    · simp [unmarked] at hv
    · simp [avoidLevel,interiorLevel]; omega
    · simp [avoidLevel,interiorLevel]; omega
    case flower he =>
      rename_i q v w
      cases v <;> cases w <;> simp [unmarked,BNode.red] at hv hw he <;>
        simp [avoidLevel,interiorLevel] <;> omega

theorem blue_increases_away {v w : S.V} (h : S.layout.Blue v w)
    (hv : S.unmarked v) (hw : S.unmarked w) : S.avoidLevel v<S.avoidLevel w := by
  cases h with
  | begin _ => simp [avoidLevel]
  | along e => simp [avoidLevel]; omega
  | @exit i w p => simp [avoidLevel]; have := i.isLt; omega
  | stay h =>
    cases h
    · simp [unmarked] at hw
    · simp [unmarked] at hv
    case load g =>
      rename_i x q w
      cases w <;> simp [unmarked] at hw
      all_goals simp [avoidLevel,interiorLevel]; have := x.isLt; omega
    case mask e _ =>
      simp [avoidLevel,interiorLevel]
      omega
    case flower he =>
      rename_i q v w
      cases v <;> cases w <;> simp [unmarked,BNode.blue] at hv hw he <;>
        simp [avoidLevel,interiorLevel] <;> omega

noncomputable def labelsV : Labels S.V S.stateSize := Vertex.labels J.exactLabels
noncomputable def marks : Finset (Fin S.stateSize) := by
  classical exact Finset.univ.image (fun (i : Option (Fin J.q)) => S.labelsV.toFin (S.markV i))

theorem marks_card : S.marks.card=J.q+1 := by
  classical
  unfold marks
  rw [Finset.card_image_of_injective]
  · simp
  · exact fun _ _ h => S.markV_inj (S.labelsV.inj h)

theorem not_mem_marks_iff (v : Fin S.stateSize) :
    v ∉ S.marks ↔ S.unmarked (S.labelsV.ofFin v) := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,hi⟩ := (S.marks_iff _).1 hn
    apply h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _, by rw [hi,S.labelsV.to_from]⟩
  · intro h hm
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp hm
    have h' := congrArg S.labelsV.ofFin e
    rw [S.labelsV.from_to] at h'
    exact (S.marks_iff _).2 ⟨i,h'⟩ h

open ILR.G2Jan01
theorem trace_avoids_increases {u w : Fin S.stateSize} {p : List (Step S.stateSize)}
    (h : Trace S.exactGraph u p w)
    (hn : ∀ v ∈ u::vertices p, v ∉ S.marks) :
    S.avoidLevel (S.labelsV.ofFin u)+p.length ≤ S.avoidLevel (S.labelsV.ofFin w) := by
  induction h with
  | nil => simp
  | @cons u v w c p he tail ih =>
    have hu := (S.not_mem_marks_iff u).1 (hn u (by simp))
    have hv := (S.not_mem_marks_iff v).1 (hn v (by simp [vertices]))
    have hil := ih (fun z hz => hn z (by simpa [vertices] using List.mem_cons_of_mem u hz))
    have hj : S.avoidLevel (S.labelsV.ofFin u) < S.avoidLevel (S.labelsV.ofFin v) := by
      cases c with
      | false =>
        change (S.exactGraph.blue u v)=true at he
        exact S.blue_increases_away ((graphOf_blue _ _ _ _ _).1 he) hu hv
      | true =>
        change (S.exactGraph.red u v)=true at he
        exact S.red_increases_away ((graphOf_red _ _ _ _ _).1 he) hu hv
    simp only [List.length_cons]
    omega

theorem end_in_head_or_destinations {G : ILR.Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) : w ∈ u::vertices p := by
  induction h with
  | nil => simp
  | cons he _ ih => simpa [vertices] using List.mem_cons_of_mem _ ih

theorem nonempty_end_in_destinations {G : ILR.Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (hp : 0<p.length) : w ∈ vertices p := by
  cases h with
  | nil => simp at hp
  | cons he tail => exact end_in_head_or_destinations tail

def Feedback (G : ILR.Graph n) (H : Finset (Fin n)) : Prop :=
  ∀ u p, SimpleCycle G u p → ∃ v, v ∈ H ∧ v ∈ vertices p

theorem marks_feedback : Feedback S.exactGraph S.marks := by
  intro u p hc
  by_contra! hh
  have um := nonempty_end_in_destinations hc.2.1 hc.1
  have h := S.trace_avoids_increases hc.2.1 (fun v hv => by
    intro hmark
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hh v hmark um
    · exact hh v hmark hv')
  have hpos := hc.1
  omega

end ILR.G2Pinned.Design.Routing

#print axioms ILR.G2Pinned.Design.Routing.marks_card
#print axioms ILR.G2Pinned.Design.Routing.trace_avoids_increases
#print axioms ILR.G2Pinned.Design.Routing.marks_feedback

