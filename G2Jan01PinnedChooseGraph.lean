
import G2Jan01PinnedPortCount

open scoped BigOperators
namespace ILR.G2Pinned.Design
variable {J : Design} (E : J.PrimeData)

abbrev Port := Fin (J.place 0 0).mr ⊕ Fin (J.place 0 0).mb
def portList (J : Design) (q : Fin J.q) : List (Port (J := J)) :=
  (J.rPorts q).map Sum.inl ++ (J.bPorts q).map Sum.inr

theorem port_count (q : Fin J.q) : (J.portList q).length ≤ 5 := by
  simp [portList]
  have h := J.rPorts_count q
  have g := J.bPorts_count q
  omega

def redSide : Port (J := J) → Bool
  | .inl _ => true
  | .inr _ => false
def placedHeads (J : Design) (u v : Nat) : Selection.HeadData (J.place u v) :=
  ⟨(J.place_heads u v).1,(J.place_heads u v).2⟩

namespace PrimeData
def coefficient (q : Fin J.q) : Port (J := J) → ZMod (E.p q)
  | .inl _ => -(J.a q : ZMod (E.p q))
  | .inr _ => 1

def phaseAt (q : Fin J.q) : J.Payload → ZMod (E.p q)
  | .flower i e => if h : i=q then BNode.phase (E.p q) (h ▸ e) else 0
  | _ => 0

def constant (q : Fin J.q) : Port (J := J) → ZMod (E.p q)
  | .inl i => 2*(J.a q : ZMod (E.p q))-3 -
      (weight (E.p q) (J.a q) 1 (((J.place 0 0).rd i).val+1) - E.phaseAt q ((J.place 0 0).reds i).head)
  | .inr i => 2*(J.a q : ZMod (E.p q))-3 -
      (weight (E.p q) (J.a q) (((J.place 0 0).bd i).val+1) 1 - E.phaseAt q ((J.place 0 0).blues i).head)

noncomputable def phaseSet (q : Fin J.q) : Finset (ZMod (E.p q)) := by
  classical exact Finset.univ.image (BNode.phase (E.p q) : J.Flower q → ZMod (E.p q))
theorem phaseSet_iff (q : Fin J.q) (a : ZMod (E.p q)) :
    a ∈ E.phaseSet q ↔ BNode.HasPhase (E.p q) (J.a q) (J.r q) (J.b q) a := by
  classical simp [phaseSet,BNode.HasPhase]

theorem phaseSet_card (q : Fin J.q) :
    (E.phaseSet q).card ≤ J.a q+J.r q+J.b q := by
  classical
  unfold phaseSet
  have h := Finset.card_image_le (s := (Finset.univ : Finset (J.Flower q)))
    (f := BNode.phase (E.p q))
  simpa [J.flower_card] using h

theorem coeff_nonzero (q : Fin J.q) (s : Port (J := J)) : E.coefficient q s ≠ 0 := by
  letI : Fact (E.p q).Prime := ⟨E.prime q⟩
  cases s with
  | inr i => exact one_ne_zero
  | inl i =>
    intro hn
    have hh : (J.a q : ZMod (E.p q))=0 := neg_eq_zero.mp hn
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).1 hh
    have h := Nat.le_of_dvd (show 0<J.a q by have := J.ha q; omega) hd
    have e := E.aLt q
    omega

noncomputable def bad (Y : Nat) (q : Fin J.q) : Finset (Fin Y × Fin Y) := by
  letI : NeZero (E.p q) := ⟨(E.prime q).ne_zero⟩
  exact Offsets.badPairUnion
    (fun i => redSide ((J.portList q).get i))
    (fun i => E.coefficient q ((J.portList q).get i))
    (fun i => E.constant q ((J.portList q).get i)) (E.phaseSet q)

theorem bad_count {Y : Nat} (q : Fin J.q) (hpY : E.p q ≤ Y) :
    E.p q*(E.bad Y q).card ≤ 10*Y*Y*(E.phaseSet q).card := by
  letI : Fact (E.p q).Prime := ⟨E.prime q⟩
  exact Offsets.badPairUnion_card (port_count q)
    (fun i => redSide ((J.portList q).get i))
    (fun i => E.coefficient q ((J.portList q).get i))
    (fun i => E.constant q ((J.portList q).get i))
    (fun i => E.coeff_nonzero q ((J.portList q).get i))
    (E.phaseSet q) (E.prime q).pos hpY

theorem red_depth_shift (u v : Nat) (i : Fin (J.place 0 0).mr) :
    ((J.place u v).rd i).val+1 = ((J.place 0 0).rd i).val+1+u := by
  change J.D+u+i.val-1+1 = J.D+0+i.val-1+1+u
  have hD := J.mask_ltD
  omega
theorem blue_depth_shift (u v : Nat) (i : Fin (J.place 0 0).mb) :
    ((J.place u v).bd i).val+1 = ((J.place 0 0).bd i).val+1+v := by
  change J.D+v+i.val-1+1 = J.D+0+i.val-1+1+v
  have hD := J.mask_ltD
  omega

theorem red_port_bad {Y : Nat} (u v : Fin Y) (q : Fin J.q)
    (i : Fin (J.place 0 0).mr) (e : J.Flower q)
    (head : ((J.place u.val v.val).reds i).head=.flower q e)
    (badPhase : BNode.HasPhase (E.p q) (J.a q) (J.r q) (J.b q)
      (2*(J.a q : ZMod (E.p q))-3-
        (weight (E.p q) (J.a q) 1 (((J.place u.val v.val).rd i).val+1)-BNode.phase (E.p q) e))) :
    (u,v) ∈ E.bad Y q := by
  letI : NeZero (E.p q) := ⟨(E.prime q).ne_zero⟩
  have h0 : ((J.place 0 0).reds i).head=.flower q e := head
  have mem : i ∈ J.rPorts q := by
    unfold rPorts
    exact List.mem_filter.mpr ⟨by simp,by simp [h0,owns]⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,mem,rfl⟩) : Sum.inl i ∈ J.portList q)
  let j : Fin (J.portList q).length := ⟨k,hk⟩
  have hentry : (J.portList q).get j = Sum.inl i := he
  change (u,v) ∈ Offsets.badPairUnion _ _ _ _
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,?_⟩
  change (u,v) ∈ Offsets.oneBadPair Y (redSide ((J.portList q).get j))
    (E.coefficient q ((J.portList q).get j)) (E.constant q ((J.portList q).get j)) (E.phaseSet q)
  rw [hentry]
  change (u,v) ∈ (Offsets.affineBad Y (E.coefficient q (Sum.inl i)) (E.constant q (Sum.inl i)) (E.phaseSet q)).product Finset.univ
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  apply (E.phaseSet_iff q _).2
  convert badPhase using 1
  rw [red_depth_shift]
  simp [coefficient,constant,h0,phaseAt,weight,Nat.cast_add]
  ring

theorem blue_port_bad {Y : Nat} (u v : Fin Y) (q : Fin J.q)
    (i : Fin (J.place 0 0).mb) (e : J.Flower q)
    (head : ((J.place u.val v.val).blues i).head=.flower q e)
    (badPhase : BNode.HasPhase (E.p q) (J.a q) (J.r q) (J.b q)
      (2*(J.a q : ZMod (E.p q))-3-
        (weight (E.p q) (J.a q) (((J.place u.val v.val).bd i).val+1) 1-BNode.phase (E.p q) e))) :
    (u,v) ∈ E.bad Y q := by
  letI : NeZero (E.p q) := ⟨(E.prime q).ne_zero⟩
  have h0 : ((J.place 0 0).blues i).head=.flower q e := head
  have mem : i ∈ J.bPorts q := by
    unfold bPorts
    exact List.mem_filter.mpr ⟨by simp,by simp [h0,owns]⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp
    (List.mem_append_right _ (List.mem_map.mpr ⟨i,mem,rfl⟩) : Sum.inr i ∈ J.portList q)
  let j : Fin (J.portList q).length := ⟨k,hk⟩
  have hentry : (J.portList q).get j = Sum.inr i := he
  change (u,v) ∈ Offsets.badPairUnion _ _ _ _
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,?_⟩
  change (u,v) ∈ Offsets.oneBadPair Y (redSide ((J.portList q).get j))
    (E.coefficient q ((J.portList q).get j)) (E.constant q ((J.portList q).get j)) (E.phaseSet q)
  rw [hentry]
  change (u,v) ∈ Finset.univ.product (Offsets.affineBad Y (E.coefficient q (Sum.inr i)) (E.constant q (Sum.inr i)) (E.phaseSet q))
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  apply (E.phaseSet_iff q _).2
  convert badPhase using 1
  rw [blue_depth_shift]
  simp [coefficient,constant,h0,phaseAt,weight,Nat.cast_add]
  ring

noncomputable def keep {Y : Nat} (u v : Fin Y) : Finset (Fin J.q) := by
  classical exact Finset.univ.filter (fun q => (u,v) ∉ E.bad Y q)

theorem keep_safe {Y : Nat} (u v : Fin Y) (q : Fin J.q) (h : q ∈ E.keep u v) :
    (u,v) ∉ E.bad Y q := by
  classical exact (Finset.mem_filter.mp h).2

noncomputable def chosenSelection {Y : Nat} (u v : Fin Y) : Selection J :=
  Selection.fromFinset (E.keep u v)

noncomputable def chosenSafe {Y : Nat} (u v : Fin Y) :
    (E.chosenSelection u v).OldSafe (J.place u.val v.val) E where
  red i j e he hn := E.keep_safe u v _ (Selection.fromFinset_keeps _ j)
    (E.red_port_bad u v _ i e he hn)
  blue i j e he hn := E.keep_safe u v _ (Selection.fromFinset_keeps _ j)
    (E.blue_port_bad u v _ i e he hn)

noncomputable def chosenRouting {Y : Nat} (u v : Fin Y) :
    (E.chosenSelection u v).design.Routing :=
  (E.chosenSelection u v).prune (J.place u.val v.val) (J.placedHeads u.val v.val)
noncomputable def chosenPrime {Y : Nat} (u v : Fin Y) : (E.chosenSelection u v).design.PrimeData :=
  (E.chosenSelection u v).prunePrime E

noncomputable def chosenSafePrivate {Y : Nat} (u v : Fin Y) :
    (E.chosenRouting u v).SafePrivate (E.chosenPrime u v) :=
  (E.chosenSelection u v).pruneSafe _ _ E (E.chosenSafe u v)

theorem chosenCover {Y : Nat} (u v : Fin Y) : (E.chosenRouting u v).Covers :=
  (E.chosenSelection u v).pruned_cover _ _ (J.covers_place u.val v.val)

theorem chosenSize {Y : Nat} (u v : Fin Y) :
    (E.chosenRouting u v).stateSize ≤ (J.place u.val v.val).stateSize :=
  (E.chosenSelection u v).pruned_size_le _ _

/-- End-to-end finite selection of a true safe pruned graph. Removed records
stay at their former absolute-port depths as empty positions. -/
theorem exists_chosen_graph {Y : Nat} (hY : 0<Y) (hprime : ∀ q, E.p q ≤ Y)
    (w : Fin J.q → ℝ) (hw : ∀ q, 0≤w q) :
    ∃ u v : Fin Y,
      (∑ q : Fin J.q, if q ∉ E.keep u v then w q else 0) ≤
        ∑ q : Fin J.q, (10*((E.phaseSet q).card : ℝ)/E.p q)*w q ∧
      Nonempty ((E.chosenRouting u v).SafePrivate (E.chosenPrime u v)) ∧
      (E.chosenRouting u v).Covers ∧
      (E.chosenRouting u v).stateSize ≤ (J.place u.val v.val).stateSize := by
  classical
  obtain ⟨u,v,hl⟩ := Offsets.weighted_selection hY (E.bad Y) E.p
    (fun q => (E.phaseSet q).card) w (fun q => (E.prime q).pos) hw (fun q => E.bad_count q (hprime q))
  exact ⟨u,v,by simpa [keep] using hl,⟨E.chosenSafePrivate u v⟩,E.chosenCover u v,E.chosenSize u v⟩

end PrimeData
end ILR.G2Pinned.Design

#print axioms ILR.G2Pinned.Design.PrimeData.bad_count
#print axioms ILR.G2Pinned.Design.PrimeData.red_port_bad
#print axioms ILR.G2Pinned.Design.PrimeData.blue_port_bad
#print axioms ILR.G2Pinned.Design.PrimeData.exists_chosen_graph

