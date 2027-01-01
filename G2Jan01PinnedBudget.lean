
import G2Jan01PinnedDiagonal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! Exact physical cardinality and an honest Lean-to-ILR finite assembly.
Payload labels count only physical flower vertices, not phase classes. -/
open scoped BigOperators

namespace ILR.G2Pinned

def Labels.equiv {P : Type} {n : Nat} (E : Labels P n) : P ≃ Fin n :=
  ⟨E.toFin,E.ofFin,E.from_to,E.to_from⟩

def Labels.ofEquiv {P : Type} {n : Nat} (E : P ≃ Fin n) : Labels P n :=
  ⟨E,E.symm,E.left_inv,E.right_inv⟩

namespace Design
variable (J : Design)

instance (i : Fin J.q) : Fintype (J.Flower i) :=
  Fintype.ofEquiv (Fin (1+(J.a i+(J.r i+J.b i-1)))) BNode.labels.equiv.symm

theorem flower_card (i : Fin J.q) : Fintype.card (J.Flower i) = J.a i+J.r i+J.b i := by
  have h := Fintype.card_congr (@BNode.labels (J.a i) (J.r i) (J.b i)).equiv
  have hr := J.hr i
  rw [Fintype.card_fin] at h
  rw [show Fintype.card (J.Flower i) = 1+(J.a i+(J.r i+J.b i-1)) from h]
  omega

def payloadEquiv :
    J.Payload ≃ (Fin 3 ⊕ (Fin J.A ⊕ (Fin (3+2*J.T) ⊕ (Sigma J.Flower)))) where
  toFun
    | .c0 => .inl 0
    | .c1 => .inl 1
    | .target => .inl 2
    | .feed i => .inr (.inl i)
    | .mask i => .inr (.inr (.inl i))
    | .flower i w => .inr (.inr (.inr ⟨i,w⟩))
  invFun
    | .inl i => if i.val=0 then .c0 else if i.val=1 then .c1 else .target
    | .inr (.inl i) => .feed i
    | .inr (.inr (.inl i)) => .mask i
    | .inr (.inr (.inr ⟨i,w⟩)) => .flower i w
  left_inv w := by cases w <;> rfl
  right_inv u := by
    rcases u with i | i | i | ⟨i,w⟩
    · have h := i.isLt
      by_cases h0 : i.val=0
      · have hij : i = 0 := Fin.ext h0
        subst i
        rfl
      · by_cases h1 : i.val=1
        · have hij : i = 1 := Fin.ext h1
          subst i
          rfl
        · have hij : i = 2 := Fin.ext (by change i.val=2; omega)
          subst i
          rfl
    · rfl
    · rfl
    · rfl

instance : Fintype J.Payload := Fintype.ofEquiv _ J.payloadEquiv.symm

def payloadSize : Nat := 3+(J.A+((3+2*J.T)+∑ i : Fin J.q, (J.a i+J.r i+J.b i)))

theorem payload_card : Fintype.card J.Payload = J.payloadSize := by
  rw [Fintype.card_congr J.payloadEquiv]
  simp [payloadSize, Fintype.card_sum, Fintype.card_sigma, J.flower_card]

noncomputable def exactLabels : Labels J.Payload J.payloadSize :=
  Labels.ofEquiv (Fintype.equivFinOfCardEq J.payload_card)

namespace Routing
variable {J} (S : J.Routing)

def stateSize : Nat := 1+(S.nr+(S.nb+J.payloadSize))

theorem state_size_formula :
    S.stateSize = S.nr+S.nb+J.A+2*J.T+7+(∑ i : Fin J.q, (J.a i+J.r i+J.b i)) := by
  unfold stateSize payloadSize
  omega

noncomputable def exactGraph : ILR.Graph S.stateSize := S.physicalGraph J.exactLabels

noncomputable def exactInputs : ILR.Inputs S.stateSize 1 := S.physicalInputs J.exactLabels

/-- Parameter passed to the physical support is a genuine input index of the
correct budget. Any ordinary local witness can be inserted without changing n. -/
theorem reachIn_of_points {n : Nat} (G : ILR.Graph n) (U : ILR.Inputs n 1) (N : Nat)
    (hN : 0 < N)
    (hw : ∀ v : Fin n, ∃ x y : Nat, 0 < x+y ∧ x+y ≤ N ∧
      ILR.IsPoint (ILR.inputSet G (U 0) x y) v) : ILR.IsReachableIn G U N := by
  refine ⟨hN,fun v => ?_⟩
  obtain ⟨x,y,hp,hc,hs⟩ := hw v
  exact ⟨0,⟨x,by omega⟩,⟨y,by omega⟩,hp,hc,hs⟩

def Covers : Prop :=
  (∀ j : Fin (3+2*J.T),
    (∃ (i : Fin S.mr) (t : Fin (S.reds i).len), (S.reds i).item t = .mask j) ∨
    (∃ (i : Fin S.mb) (t : Fin (S.blues i).len), (S.blues i).item t = .mask j)) ∧
  (∀ (k : Fin J.q) (v : J.Flower k),
    (∃ (i : Fin S.mr) (t : Fin (S.reds i).len), (S.reds i).item t = .flower k v) ∨
    (∃ (i : Fin S.mb) (t : Fin (S.blues i).len), (S.blues i).item t = .flower k v))

theorem all_witnesses {P N : Nat} (Q : S.Conditions P) (hc : S.Covers)
    (hr : S.nr+J.m+1 ≤ N) (hb : S.nb+J.m+1 ≤ N)
    (ht : 6+2*TargetIndex J.T P ≤ N) :
    ILR.IsReachableIn S.exactGraph S.exactInputs N := by
  have posN : 0 < N := by omega
  apply reachIn_of_points _ _ N posN
  intro v
  let E := Vertex.labels (nr := S.nr) (nb := S.nb) J.exactLabels
  let w := E.ofFin v
  rw [← E.to_from v]
  change ∃ x y, 0 < x+y ∧ x+y ≤ N ∧
    IsPoint (inputSet S.exactGraph (S.exactInputs 0) x y) (E.toFin w)
  have slots : ∀ u : J.Payload,
      ((∃ (i : Fin S.mr) (t : Fin (S.reds i).len), (S.reds i).item t = u) ∨
        (∃ (i : Fin S.mb) (t : Fin (S.blues i).len), (S.blues i).item t = u)) →
      ∃ x y : Nat, 0 < x+y ∧ x+y ≤ N ∧
        IsPoint (inputSet S.exactGraph (S.exactInputs 0) x y) (E.toFin (.core u)) := by
    intro u hs
    rcases hs with ⟨i,t,rfl⟩ | ⟨i,t,rfl⟩
    · have hd := (S.rd i).isLt
      have hlt := t.isLt
      have hlen := S.redShort i
      refine ⟨t.val+2,(S.rd i).val+1,by omega,by omega,?_⟩
      exact S.red_lane_input_singleton J.exactLabels i t.val t.isLt
    · have hd := (S.bd i).isLt
      have hlt := t.isLt
      have hlen := S.blueShort i
      refine ⟨(S.bd i).val+2,t.val+1,by omega,by omega,?_⟩
      exact S.blue_lane_input_singleton J.exactLabels i t.val t.isLt
  cases w with
  | root =>
    refine ⟨1,0,by omega,by omega,?_⟩
    apply (S.physical_point_iff J.exactLabels 0 0 .root 0).mpr
    intro v
    exact ⟨S.layout.isotropic_root,fun h => h.symm ▸ Path.nil⟩
  | redSpine i =>
    have hi := i.isLt
    refine ⟨i.val+2,0,by omega,by omega,?_⟩
    exact (S.physical_point_iff J.exactLabels _ _ _ 0).mpr (S.layout.pure_red_singleton i)
  | blueSpine i =>
    have hi := i.isLt
    refine ⟨1,i.val+1,by omega,by omega,?_⟩
    exact (S.physical_point_iff J.exactLabels _ _ _ 0).mpr (S.layout.pure_blue_singleton i)
  | core u =>
    cases u with
    | c0 =>
      have hm := J.hm
      refine ⟨4,1,by omega,by omega,?_⟩
      exact (S.physical_point_iff J.exactLabels _ _ _ 0).mpr S.clock0_isolates
    | c1 =>
      have hm := J.hm
      refine ⟨5,1,by omega,by omega,?_⟩
      exact (S.physical_point_iff J.exactLabels _ _ _ 0).mpr S.clock1_isolates
    | feed i =>
      have hi := i.isLt
      have hm := J.hAm
      have hnr := S.hr
      refine ⟨(6+i.val)+1,1,by omega,by omega,?_⟩
      exact (S.physical_point_iff J.exactLabels _ _ _ 0).mpr (S.feed_isolates i)
    | mask j => exact slots (.mask j) (hc.1 j)
    | flower k v => exact slots (.flower k v) (hc.2 k v)
    | target =>
      obtain ⟨x,y,hb,hp⟩ := (S.exact_target_horizon J.exactLabels Q N).2 ht
      have hp' := (S.target_point_iff J.exactLabels Q x y 0).1 hp
      obtain ⟨t,_,_,hx,hy⟩ := hp'
      exact ⟨x,y,by omega,hb,hp⟩

/-- Equality of the reachability threshold under the same finite graph budget.
The geometric horizon inequalities say the target is the slowest state. -/
theorem reachability_threshold {P : Nat} (Q : S.Conditions P) (hc : S.Covers)
    (hr : S.nr+J.m+1 ≤ 6+2*TargetIndex J.T P)
    (hb : S.nb+J.m+1 ≤ 6+2*TargetIndex J.T P) (N : Nat) :
    ILR.IsReachableIn S.exactGraph S.exactInputs N ↔ 6+2*TargetIndex J.T P ≤ N := by
  constructor
  · intro h
    obtain ⟨c,x,y,_,hN,h₀⟩ := h.2 (S.physicalTarget J.exactLabels)
    have he : c = 0 := Fin.ext (by have := c.isLt; omega)
    subst c
    exact (S.exact_target_horizon J.exactLabels Q N).1 ⟨x.val,y.val,hN,h₀⟩
  · exact fun h => S.all_witnesses Q hc (by omega) (by omega) h

end Routing
end Design
end ILR.G2Pinned

#print axioms ILR.G2Pinned.Design.flower_card
#print axioms ILR.G2Pinned.Design.payload_card
#print axioms ILR.G2Pinned.Design.Routing.state_size_formula
#print axioms ILR.G2Pinned.Design.Routing.all_witnesses
#print axioms ILR.G2Pinned.Design.Routing.reachability_threshold

