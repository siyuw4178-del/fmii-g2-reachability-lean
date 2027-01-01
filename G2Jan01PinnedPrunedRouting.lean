
import G2Jan01PinnedPruneCore

namespace ILR.G2Pinned.Design.Selection
variable {J : Design} (K : Selection J) (S : J.Routing)

noncomputable def redIndices : List (Fin S.mr) := by
  classical exact (List.finRange S.mr).filter (fun i => decide (K.retained (S.reds i).head))
noncomputable def blueIndices : List (Fin S.mb) := by
  classical exact (List.finRange S.mb).filter (fun i => decide (K.retained (S.blues i).head))

theorem redIndices_iff (i : Fin S.mr) :
    i ∈ K.redIndices S ↔ K.retained (S.reds i).head := by
  classical simp [redIndices,List.finRange]
theorem blueIndices_iff (i : Fin S.mb) :
    i ∈ K.blueIndices S ↔ K.retained (S.blues i).head := by
  classical simp [blueIndices,List.finRange]

theorem finRange_sorted (n : Nat) : (List.finRange n).Pairwise (fun (i j : Fin n) => i.val<j.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  simpa only [List.getElem_finRange] using h

theorem red_indices_order (i j : Fin (K.redIndices S).length) (h : i.val<j.val) :
    ((K.redIndices S).get i).val<((K.redIndices S).get j).val := by
  classical
  have hs : (K.redIndices S).Pairwise (fun a b => a.val<b.val) :=
    (finRange_sorted S.mr).filter _
  exact (List.pairwise_iff_getElem.mp hs) i.val j.val i.isLt j.isLt h

theorem blue_indices_order (i j : Fin (K.blueIndices S).length) (h : i.val<j.val) :
    ((K.blueIndices S).get i).val<((K.blueIndices S).get j).val := by
  classical
  have hs : (K.blueIndices S).Pairwise (fun a b => a.val<b.val) :=
    (finRange_sorted S.mb).filter _
  exact (List.pairwise_iff_getElem.mp hs) i.val j.val i.isLt j.isLt h

theorem red_index_safe (i : Fin (K.redIndices S).length) :
    K.retained (S.reds ((K.redIndices S).get i)).head :=
  (K.redIndices_iff S _).1 (List.get_mem _ _)
theorem blue_index_safe (i : Fin (K.blueIndices S).length) :
    K.retained (S.blues ((K.blueIndices S).get i)).head :=
  (K.blueIndices_iff S _).1 (List.get_mem _ _)

structure HeadData (S : J.Routing) where
  red : ∀ i, Routing.PrivateHead (S.reds i).head
  blue : ∀ i, Routing.PrivateHead (S.blues i).head

/-- The crucial unchanged absolute depth condition: depths come from the
original index, not the position in the shortened list. -/
noncomputable def prune (H : HeadData S) : K.design.Routing where
  nr := S.nr
  nb := S.nb
  hr := S.hr
  mr := (K.redIndices S).length
  mb := (K.blueIndices S).length
  rd i := S.rd ((K.redIndices S).get i)
  bd i := S.bd ((K.blueIndices S).get i)
  reds i := K.redRun (S.reds _) (H.red _) (K.red_index_safe S i)
  blues i := K.blueRun (S.blues _) (H.blue _) (K.blue_index_safe S i)
  rdFar i := S.rdFar ((K.redIndices S).get i)
  bdFar i := S.bdFar ((K.blueIndices S).get i)
  rdInc i j h := S.rdInc _ _ (K.red_indices_order S i j h)
  bdInc i j h := S.bdInc _ _ (K.blue_indices_order S i j h)
  redOrder i j h := S.redOrder _ _ (K.red_indices_order S i j h)
  blueOrder i j h := S.blueOrder _ _ (K.blue_indices_order S i j h)
  redShort i := S.redShort ((K.redIndices S).get i)
  blueShort i := S.blueShort ((K.blueIndices S).get i)

theorem no_red_renumber (H : HeadData S) (i : Fin (K.prune S H).mr) :
    (K.prune S H).rd i = S.rd ((K.redIndices S).get i) := rfl
theorem no_blue_renumber (H : HeadData S) (i : Fin (K.prune S H).mb) :
    (K.prune S H).bd i = S.bd ((K.blueIndices S).get i) := rfl

theorem pruned_red_item (H : HeadData S) (i : Fin (K.prune S H).mr)
    (t : Fin ((K.prune S H).reds i).len) :
    K.embed (((K.prune S H).reds i).item t) = (S.reds ((K.redIndices S).get i)).item t :=
  K.redRun_embed _ (H.red _) (K.red_index_safe S i) t
theorem pruned_blue_item (H : HeadData S) (i : Fin (K.prune S H).mb)
    (t : Fin ((K.prune S H).blues i).len) :
    K.embed (((K.prune S H).blues i).item t) = (S.blues ((K.blueIndices S).get i)).item t :=
  K.blueRun_embed _ (H.blue _) (K.blue_index_safe S i) t

theorem pruned_red_head (H : HeadData S) (i : Fin (K.prune S H).mr) :
    K.embed (((K.prune S H).reds i).head) = (S.reds ((K.redIndices S).get i)).head :=
  K.pruned_red_item S H i _
theorem pruned_blue_head (H : HeadData S) (i : Fin (K.prune S H).mb) :
    K.embed (((K.prune S H).blues i).head) = (S.blues ((K.blueIndices S).get i)).head :=
  K.pruned_blue_item S H i _

theorem pruned_headData (H : HeadData S) :
    HeadData (K.prune S H) :=
  ⟨fun i => (K.private_head_iff _).2 (by rw [K.pruned_red_head S H]; exact H.red _),
    fun i => (K.private_head_iff _).2 (by rw [K.pruned_blue_head S H]; exact H.blue _)⟩

theorem pruned_red_cover (H : HeadData S) {w : K.design.Payload}
    (h : ∃ (i : Fin S.mr) (t : Fin (S.reds i).len), (S.reds i).item t = K.embed w) :
    ∃ (i : Fin (K.prune S H).mr) (t : Fin ((K.prune S H).reds i).len),
      ((K.prune S H).reds i).item t = w := by
  obtain ⟨i,t,he⟩ := h
  have hk : K.retained (S.reds i).head :=
    K.retained_start_from_end (H.red i) ((S.reds i).reaches t.val t.isLt)
      (he.symm ▸ K.retained_embed w)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((K.redIndices_iff S i).2 hk)
  let j' : Fin (K.prune S H).mr := ⟨j,hj⟩
  have heq : (K.redIndices S).get j' = i := eq
  have lenEq : ((K.prune S H).reds j').len = (S.reds i).len := by
    change (S.reds ((K.redIndices S).get j')).len = _
    rw [heq]
  let t' := Fin.cast lenEq.symm t
  refine ⟨j',t',K.embed_injective ?_⟩
  rw [K.pruned_red_item S H]
  -- Avoid dependent rewriting the record and index at once.
  have ht : ∃ h : (K.redIndices S).get j' = i,
      (S.reds ((K.redIndices S).get j')).item t' = (S.reds i).item t := by
    exists heq
    have aux : ∀ (i₀ : Fin S.mr) (e : i₀=i) (z : Fin (S.reds i₀).len),
        z.val=t.val → (S.reds i₀).item z=(S.reds i).item t := by
      intro i₀ e z ev
      subst i₀
      have ez : z=t := Fin.ext ev
      rw [ez]
    exact aux _ heq t' rfl
  exact ht.choose_spec.trans he

theorem pruned_blue_cover (H : HeadData S) {w : K.design.Payload}
    (h : ∃ (i : Fin S.mb) (t : Fin (S.blues i).len), (S.blues i).item t = K.embed w) :
    ∃ (i : Fin (K.prune S H).mb) (t : Fin ((K.prune S H).blues i).len),
      ((K.prune S H).blues i).item t = w := by
  obtain ⟨i,t,he⟩ := h
  have hk : K.retained (S.blues i).head :=
    K.retained_start_from_end (H.blue i) ((S.blues i).reaches t.val t.isLt).flip
      (he.symm ▸ K.retained_embed w)
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((K.blueIndices_iff S i).2 hk)
  let j' : Fin (K.prune S H).mb := ⟨j,hj⟩
  have heq : (K.blueIndices S).get j' = i := eq
  have lenEq : ((K.prune S H).blues j').len = (S.blues i).len := by
    change (S.blues ((K.blueIndices S).get j')).len = _
    rw [heq]
  let t' := Fin.cast lenEq.symm t
  refine ⟨j',t',K.embed_injective ?_⟩
  rw [K.pruned_blue_item S H]
  have aux : ∀ (i₀ : Fin S.mb) (e : i₀=i) (z : Fin (S.blues i₀).len),
      z.val=t.val → (S.blues i₀).item z=(S.blues i).item t := by
    intro i₀ e z ev
    subst i₀
    have ez : z=t := Fin.ext ev
    rw [ez]
  exact (aux _ heq t' rfl).trans he

theorem pruned_cover (H : HeadData S) (cover : S.Covers) : (K.prune S H).Covers := by
  constructor
  · intro j
    exact (cover.1 j).imp (K.pruned_red_cover S H) (K.pruned_blue_cover S H)
  · intro i v
    exact (cover.2 (K.old i) v).imp (K.pruned_red_cover S H) (K.pruned_blue_cover S H)

theorem pruned_size_le (H : HeadData S) : (K.prune S H).stateSize ≤ S.stateSize := by
  have h := Fintype.card_le_of_injective K.embed K.embed_injective
  rw [Design.payload_card,Design.payload_card] at h
  unfold Routing.stateSize
  change 1+(S.nr+(S.nb+K.design.payloadSize)) ≤ 1+(S.nr+(S.nb+J.payloadSize))
  omega

def prunePrime (E : J.PrimeData) : K.design.PrimeData where
  p i := E.p (K.old i)
  prime i := E.prime (K.old i)
  distinct := fun _ _ h => K.injective (E.distinct h)
  det i := E.det (K.old i)
  twoR i := E.twoR (K.old i)
  aLt i := E.aLt (K.old i)
  Amax i := E.Amax (K.old i)
  proper i := E.proper (K.old i)
  Tdef := E.Tdef
  gate_iff x i e := E.gate_iff x (K.old i) e

/-- Offset safety tested at the old physical depth. Only kept moduli must
pass the test; failed bundles are then entirely discarded. -/
structure OldSafe (E : J.PrimeData) where
  red : ∀ (i : Fin S.mr) (j : Fin K.size) (e : J.Flower (K.old j)),
    (S.reds i).head = .flower (K.old j) e →
    ¬ BNode.HasPhase (E.p (K.old j)) (J.a (K.old j)) (J.r (K.old j)) (J.b (K.old j))
      (2*(J.a (K.old j) : ZMod (E.p (K.old j)))-3-
        (weight (E.p (K.old j)) (J.a (K.old j)) 1 ((S.rd i).val+1)-BNode.phase (E.p (K.old j)) e))
  blue : ∀ (i : Fin S.mb) (j : Fin K.size) (e : J.Flower (K.old j)),
    (S.blues i).head = .flower (K.old j) e →
    ¬ BNode.HasPhase (E.p (K.old j)) (J.a (K.old j)) (J.r (K.old j)) (J.b (K.old j))
      (2*(J.a (K.old j) : ZMod (E.p (K.old j)))-3-
        (weight (E.p (K.old j)) (J.a (K.old j)) ((S.bd i).val+1) 1-BNode.phase (E.p (K.old j)) e))

theorem pruneSafe (H : HeadData S) (E : J.PrimeData) (safe : K.OldSafe S E) :
    (K.prune S H).SafePrivate (K.prunePrime E) := by
  refine ⟨(K.pruned_headData S H).red,(K.pruned_headData S H).blue,?_,?_⟩
  · intro i j e h
    have he := congrArg K.embed h
    rw [K.pruned_red_head S H] at he
    exact safe.red _ j e he
  · intro i j e h
    have he := congrArg K.embed h
    rw [K.pruned_blue_head S H] at he
    exact safe.blue _ j e he

noncomputable def fromFinset (keep : Finset (Fin J.q)) : Selection J where
  size := keep.card
  old j := (keep.equivFin.symm j).val
  injective := fun _ _ h => keep.equivFin.symm.injective (Subtype.ext h)

theorem fromFinset_keeps (keep : Finset (Fin J.q)) (j : Fin (fromFinset keep).size) :
    (fromFinset keep).old j ∈ keep := (keep.equivFin.symm j).property


theorem red_ports_induced (H : HeadData S) (i : Fin S.nb) (v : K.design.Payload) :
    (K.prune S H).layout.redPort i v ↔ S.layout.redPort i (K.embed v) := by
  constructor
  · rintro ⟨k,hk,hw⟩
    exact ⟨_,hk,(congrArg K.embed hw).trans (K.pruned_red_head S H k)⟩
  · rintro ⟨k,hk,hw⟩
    have keep : K.retained (S.reds k).head := hw ▸ K.retained_embed v
    obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp ((K.redIndices_iff S k).2 keep)
    let h : Fin (K.prune S H).mr := ⟨n,hn⟩
    have hindex : (K.redIndices S).get h=k := he
    refine ⟨h,?_,K.embed_injective ?_⟩
    · change S.rd ((K.redIndices S).get h)=i
      rwa [hindex]
    · rw [K.pruned_red_head S H,hindex]
      exact hw

theorem blue_ports_induced (H : HeadData S) (i : Fin S.nr) (v : K.design.Payload) :
    (K.prune S H).layout.bluePort i v ↔ S.layout.bluePort i (K.embed v) := by
  constructor
  · rintro (⟨k,hk,hw⟩ | ⟨hk,hw⟩ | ⟨hk,hw⟩ | ⟨hk,hw⟩)
    · exact Or.inl ⟨_,hk,(congrArg K.embed hw).trans (K.pruned_blue_head S H k)⟩
    · exact Or.inr (Or.inl ⟨hk,congrArg K.embed hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk,congrArg K.embed hw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hk,congrArg K.embed hw⟩))
  · rintro (⟨k,hk,hw⟩ | ⟨hk,hw⟩ | ⟨hk,hw⟩ | ⟨hk,hw⟩)
    · have keep : K.retained (S.blues k).head := hw ▸ K.retained_embed v
      obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp ((K.blueIndices_iff S k).2 keep)
      let h : Fin (K.prune S H).mb := ⟨n,hn⟩
      have hindex : (K.blueIndices S).get h=k := he
      refine Or.inl ⟨h,?_,K.embed_injective ?_⟩
      · change S.bd ((K.blueIndices S).get h)=i
        rwa [hindex]
      · rw [K.pruned_blue_head S H,hindex]
        exact hw
    · exact Or.inr (Or.inl ⟨hk,K.embed_injective hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk,K.embed_injective hw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hk,K.embed_injective hw⟩))

def vertexEmbed : Vertex S.nr S.nb K.design.Payload → S.V
  | .root => .root
  | .redSpine i => .redSpine i
  | .blueSpine i => .blueSpine i
  | .core v => .core (K.embed v)

theorem vertexEmbed_inj : Function.Injective (K.vertexEmbed S) := by
  intro v w h
  cases v <;> cases w <;> simp only [vertexEmbed] at h <;> try cases h <;> try rfl
  case core.core j i =>
    exact congrArg Vertex.core (K.embed_injective (Vertex.core.inj h))

theorem red_graph_induced (H : HeadData S) (v w : (K.prune S H).V) :
    (K.prune S H).layout.Red v w ↔ S.layout.Red (K.vertexEmbed S v) (K.vertexEmbed S w) := by
  constructor
  · intro h
    cases h with
    | begin e => exact .begin e
    | along e => exact .along e
    | exit h => exact .exit ((K.red_ports_induced S H _ _).1 h)
    | stay h => exact .stay (K.embed_R_forward h)
  · intro h
    cases v <;> cases w <;> simp only [vertexEmbed] at h
    all_goals cases h
    case root.redSpine.begin => exact .begin ‹_›
    case redSpine.redSpine.along => exact .along ‹_›
    case blueSpine.core.exit => exact .exit ((K.red_ports_induced S H _ _).2 ‹_›)
    case core.core.stay => exact .stay (K.embed_R_backward ‹_›)

theorem blue_graph_induced (H : HeadData S) (v w : (K.prune S H).V) :
    (K.prune S H).layout.Blue v w ↔ S.layout.Blue (K.vertexEmbed S v) (K.vertexEmbed S w) := by
  constructor
  · intro h
    cases h with
    | begin e => exact .begin e
    | along e => exact .along e
    | exit h => exact .exit ((K.blue_ports_induced S H _ _).1 h)
    | stay h => exact .stay (K.embed_B_forward h)
  · intro h
    cases v <;> cases w <;> simp only [vertexEmbed] at h
    all_goals cases h
    case root.blueSpine.begin => exact .begin ‹_›
    case blueSpine.blueSpine.along => exact .along ‹_›
    case redSpine.core.exit => exact .exit ((K.blue_ports_induced S H _ _).2 ‹_›)
    case core.core.stay => exact .stay (K.embed_B_backward ‹_›)

/-- Original finite ILR adjacency is preserved at all pairs of kept
states, including port entrances. -/
theorem true_ILR_graph_induced (H : HeadData S)
    (v w : (K.prune S H).V) :
    let Ee := Vertex.labels (nr := S.nr) (nb := S.nb) K.design.exactLabels
    let Eo := Vertex.labels (nr := S.nr) (nb := S.nb) J.exactLabels
    ((K.prune S H).exactGraph.red (Ee.toFin v) (Ee.toFin w) =
      S.exactGraph.red (Eo.toFin (K.vertexEmbed S v)) (Eo.toFin (K.vertexEmbed S w))) ∧
    ((K.prune S H).exactGraph.blue (Ee.toFin v) (Ee.toFin w) =
      S.exactGraph.blue (Eo.toFin (K.vertexEmbed S v)) (Eo.toFin (K.vertexEmbed S w))) := by
  intro Ee Eo
  constructor <;> apply Bool.eq_iff_iff.mpr
  · change (graphOf Ee _ _).red _ _ = true ↔ (graphOf Eo _ _).red _ _ = true
    rw [graphOf_red,graphOf_red,Ee.from_to,Ee.from_to,Eo.from_to,Eo.from_to]
    exact K.red_graph_induced S H v w
  · change (graphOf Ee _ _).blue _ _ = true ↔ (graphOf Eo _ _).blue _ _ = true
    rw [graphOf_blue,graphOf_blue,Ee.from_to,Ee.from_to,Eo.from_to,Eo.from_to]
    exact K.blue_graph_induced S H v w

end ILR.G2Pinned.Design.Selection

#print axioms ILR.G2Pinned.Design.Selection.no_red_renumber
#print axioms ILR.G2Pinned.Design.Selection.no_blue_renumber
#print axioms ILR.G2Pinned.Design.Selection.pruned_cover
#print axioms ILR.G2Pinned.Design.Selection.pruned_size_le
#print axioms ILR.G2Pinned.Design.Selection.pruneSafe

#print axioms ILR.G2Pinned.Design.Selection.true_ILR_graph_induced

