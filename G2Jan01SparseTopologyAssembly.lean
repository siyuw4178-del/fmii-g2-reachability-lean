import G2Jan01SparseTopologyActualBlocks

namespace ILR.G2Jan01.Sparse

abbrev Attachment (α : Type) := PhysicalBlock α × α

def attachedBlocksDisjoint (L : List (Attachment α)) : Prop :=
  L.Pairwise (fun A B => blockDisjoint A.1 B.1)

theorem assembly_certificate [DecidableEq α] (base : BagCertificate α) (L : List (Attachment α))
    (pairwise : attachedBlocksDisjoint L)
    (separate : ∀ A∈L, ∀ x, base.has x → ¬A.1.cert.has x)
    (stems : ∀ A∈L, base.has A.2) :
    ∃ C : BagCertificate α,
      (∀ x,C.has x ↔ base.has x ∨ ∃ A∈L,A.1.cert.has x) ∧
      (∀ u v, base.coversEdge u v → C.coversEdge u v) ∧
      (∀ A∈L, ∀ u v, A.1.cert.coversEdge u v → C.coversEdge u v) ∧
      (∀ A∈L, C.coversEdge A.2 A.1.anchor) := by
  induction L generalizing base with
  | nil =>
    exact ⟨base,by simp,fun _ _ h => h,by simp,by simp⟩
  | cons A L ih =>
    obtain ⟨a,ha⟩ := stems A (by simp)
    obtain ⟨b,hb⟩ := A.1.anchorHas
    obtain ⟨M,mHas,mEdges,mBridge⟩ := attach_bridge_certificate base A.1.cert A.2 A.1.anchor a b ha hb
      (separate A (by simp))
    have pair := List.pairwise_cons.mp pairwise
    have sep' : ∀ B∈L, ∀ z, M.has z → ¬B.1.cert.has z := by
      intro B hB z hz
      rcases (mHas z).1 hz with h|h
      · exact separate B (by simp [hB]) z h
      · exact pair.1 B hB z h
    have stems' : ∀ B∈L,M.has B.2 :=
      fun B hB => (mHas _).2 (Or.inl (stems B (by simp [hB])))
    obtain ⟨C,cHas,cBase,cParts,cBridges⟩ := ih M pair.2 sep' stems'
    refine ⟨C,?_,?_,?_,?_⟩
    · intro z
      rw [cHas,mHas]
      simp only [List.mem_cons,exists_eq_or_imp]
      tauto
    · intro u v h
      exact cBase u v (mEdges u v (Or.inl h))
    · intro B hB u v h
      rcases List.mem_cons.mp hB with rfl|hB
      · exact cBase u v (mEdges u v (Or.inr h))
      · exact cParts _ hB u v h
    · intro B hB
      rcases List.mem_cons.mp hB with rfl|hB
      · exact cBase _ _ mBridge
      · exact cBridges B hB

def stemAt (k pad : Nat) : Fin (k+1)→Fin (extraN k pad) :=
  Fin.cases (extraSink k pad) (extraAt k pad)

def actualAttachment (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    Fin ((As.length+1)+1) → Attachment (Fin (oldN As T+addedN As pad)) :=
  fun i => ((oldBlockAt As T pos i).map (leftEmb (oldN As T) (addedN As pad)),
    (stemAt (As.length+1) pad i).natAdd (oldN As T))

def spineCertificate (As : List ThetaSpec) (T pad : Nat) :
    BagCertificate (Fin (oldN As T+addedN As pad)) :=
  (fanCertificate (extraFan (As.length+1) pad) (by simp [extraN])).map (rightEmb (oldN As T) (addedN As pad))

theorem actual_attachments_disjoint (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    attachedBlocksDisjoint (List.ofFn (actualAttachment As T pad pos)) := by
  have d := (oldBlock_cover As T pos).1
  have dm := List.pairwise_map.mpr (d.imp (fun h => map_disjoint (leftEmb (oldN As T) (addedN As pad)) h))
  have hm : (List.ofFn (actualAttachment As T pad pos)).map Prod.fst =
      (List.ofFn (oldBlockAt As T pos)).map (fun C => C.map (leftEmb (oldN As T) (addedN As pad))) := by
    simp [List.map_ofFn,actualAttachment,Function.comp_def]
  unfold attachedBlocksDisjoint
  apply (List.pairwise_map (f := Prod.fst) (R := blockDisjoint)).mp
  rw [hm]
  exact dm

theorem actual_attachments_separate (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    ∀ A∈List.ofFn (actualAttachment As T pad pos), ∀ x, (spineCertificate As T pad).has x → ¬A.1.cert.has x := by
  intro A hA x hx hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
  obtain ⟨v,hv,ev⟩ := (map_has_exact _ (rightEmb (oldN As T) (addedN As pad)) x).1 hx
  obtain ⟨u,hu,eu⟩ := (map_has_exact _ (leftEmb (oldN As T) (addedN As pad)) x).1 hy
  have e := congrArg Fin.val (eu.trans ev.symm)
  simp [leftEmb,rightEmb] at e
  have h := u.isLt
  omega

theorem actual_stems_covered (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    ∀ A∈List.ofFn (actualAttachment As T pad pos), (spineCertificate As T pad).has A.2 := by
  intro A hA
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
  exact (map_has_exact _ _ _).2 ⟨stemAt (As.length+1) pad i,fan_vertex_cover (extraFan (As.length+1) pad) _,rfl⟩

/-- The complete actual weakly-connected state graph has an explicit
width-two tree decomposition (BagTree path blocks and size-two bridge
bags, every state/edge covered, every state's bags connected). -/
theorem connected_width_two (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    ∃ C : BagCertificate (Fin (oldN As T+addedN As pad)),
      (∀ v,C.has v) ∧ ∀ u v,UndirEdge (connectedGraph As T pad pos) u v → C.coversEdge u v := by
  obtain ⟨C,has,spineEdges,blockEdges,bridges⟩ := assembly_certificate (spineCertificate As T pad)
    (List.ofFn (actualAttachment As T pad pos)) (actual_attachments_disjoint As T pad pos)
    (actual_attachments_separate As T pad pos) (actual_stems_covered As T pad pos)
  have old := oldBlock_cover As T pos
  have liftBlock (i : Fin ((As.length+1)+1)) (u v : Fin (oldN As T))
      (h : (oldBlockAt As T pos i).cert.coversEdge u v) :
      C.coversEdge (u.castAdd (addedN As pad)) (v.castAdd (addedN As pad)) :=
    blockEdges _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ _ (map_edge _ _ _ _ h)
  have bridge0 : C.coversEdge ((extraSink (As.length+1) pad).natAdd (oldN As T))
      ((actualBridgeData As T pad pos).clockExit.castAdd (addedN As pad)) := by
    have h := bridges (actualAttachment As T pad pos 0) (List.mem_ofFn.mpr ⟨0,rfl⟩)
    exact h
  have bridgePort (i : Fin (As.length+1)) :
    C.coversEdge ((extraAt (As.length+1) pad i).natAdd (oldN As T))
      (((actualBridgeData As T pad pos).port i).castAdd (addedN As pad)) := by
    have h := bridges (actualAttachment As T pad pos i.succ) (List.mem_ofFn.mpr ⟨i.succ,rfl⟩)
    change C.coversEdge _ ((oldBlockAt As T pos i.succ).anchor.castAdd _) at h
    rw [oldBlockAt_anchor_succ As T pad pos] at h
    exact h
  have symm (u v : Fin (oldN As T+addedN As pad)) (h : C.coversEdge u v) : C.coversEdge v u := by
    obtain ⟨i,hu,hv⟩ := h
    exact ⟨i,hv,hu⟩
  refine ⟨C,?_,?_⟩
  · intro v
    apply (has v).2
    rcases fin_join_cases v with ⟨u,rfl⟩|⟨z,rfl⟩
    · obtain ⟨B,hB,h⟩ := old.2.1 u
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
      exact Or.inr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(map_has_exact _ _ _).2 ⟨u,h,rfl⟩⟩
    · exact Or.inl ((map_has_exact _ _ _).2 ⟨z,fan_vertex_cover (extraFan (As.length+1) pad) _,rfl⟩)
  · intro u v hv
    unfold connectedGraph UndirEdge at hv
    rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩
    · have he : UndirEdge (sparseGraph As T 0) a b := by simpa [UndirEdge] using hv
      obtain ⟨B,hB,hab⟩ := old.2.2 a b he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
      exact liftBlock i _ _ hab
    · simp [toPort_iff] at hv
      rcases hv with ⟨e,z⟩|⟨i,hi,ei⟩
      · have eb : b=extraSink (As.length+1) pad := Fin.ext z
        subst a; subst b
        exact symm _ _ bridge0
      · have eb : b=extraAt (As.length+1) pad i := Fin.ext hi
        subst b
        rw [←ei]
        exact symm _ _ (bridgePort i)
    · simp [toPort_iff] at hv
      rcases hv with ⟨i,hi,ei⟩|⟨e,z⟩
      · have ea : a=extraAt (As.length+1) pad i := Fin.ext hi
        subst a
        rw [←ei]
        exact bridgePort i
      · have ea : a=extraSink (As.length+1) pad := Fin.ext z
        subst b; subst a
        exact bridge0
    · have he : UndirEdge (extraBlock (As.length+1) pad) a b := by simpa [UndirEdge,extraBlock] using hv
      exact spineEdges _ _ (map_edge _ _ _ _ (fan_edge_cover (extraFan (As.length+1) pad) a b he))

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.assembly_certificate
#print axioms ILR.G2Jan01.Sparse.connected_width_two

