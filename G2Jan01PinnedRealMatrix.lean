
import G2Jan01PinnedPrimeAssembly
import ILRMathlib.RealMatrixBridge

/-! The symbolic finite graph is realized as the original real nonnegative
FM-II system, with exactly one channel whose inputs are e₁ and zero. -/
namespace ILR.G2Pinned.Design.Routing
variable {J : Design} (S : J.Routing)

noncomputable def matrixSystem : ILR.FMII.System S.stateSize 1 where
  A₁ v u := if S.exactGraph.red u v then 1 else 0
  A₂ v u := if S.exactGraph.blue u v then 1 else 0
  B₁ v _ := if v = S.physicalRoot J.exactLabels then 1 else 0
  B₂ _ _ := 0
  A₁_nonneg v u := by split <;> norm_num
  A₂_nonneg v u := by split <;> norm_num
  B₁_nonneg v i := by split <;> norm_num
  B₂_nonneg v i := by norm_num

theorem matrixSystem_root : S.physicalRoot J.exactLabels = (⟨0,by unfold stateSize; omega⟩ : Fin S.stateSize) :=
  Fin.ext (S.root_index_zero J.exactLabels)

theorem matrixSystem_B1 (v : Fin S.stateSize) (i : Fin 1) :
    S.matrixSystem.B₁ v i = if v.val = 0 then 1 else 0 := by
  unfold matrixSystem
  change (if v=S.physicalRoot J.exactLabels then (1 : ℝ) else 0) = _
  simp [S.matrixSystem_root,Fin.ext_iff]

theorem matrixSystem_B2 (v : Fin S.stateSize) (i : Fin 1) : S.matrixSystem.B₂ v i = 0 := rfl

theorem matrixSystem_graph : S.matrixSystem.graph = S.exactGraph := by
  have red : S.matrixSystem.graph.red = S.exactGraph.red := by
    funext u v
    cases h : S.exactGraph.red u v <;> simp [ILR.FMII.System.graph,matrixSystem,h]
  have blue : S.matrixSystem.graph.blue = S.exactGraph.blue := by
    funext u v
    cases h : S.exactGraph.blue u v <;> simp [ILR.FMII.System.graph,matrixSystem,h]
  cases h₁ : S.matrixSystem.graph
  cases h₂ : S.exactGraph
  rw [h₁,h₂] at red blue
  simp at red blue
  subst_vars
  rfl

theorem matrixSystem_inputs : S.matrixSystem.inputs = S.exactInputs := by
  funext i
  change (⟨_,_⟩ : ILR.InputSupport S.stateSize) = ILR.G2Pinned.pin (S.physicalRoot J.exactLabels)
  unfold ILR.G2Pinned.pin
  congr 1
  · funext v
    by_cases h : v = S.physicalRoot J.exactLabels <;>
      simp [ILR.FMII.support,matrixSystem,ILR.single,h]
  · funext v
    simp [ILR.FMII.support,matrixSystem,ILR.empty]

theorem matrixSystem_cone_threshold (E : PrimeData J) (C : S.SafePrivate E) (cover : S.Covers)
    (hr : S.nr+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP)
    (hb : S.nb+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP) (N : Nat) (hN : 0 < N) :
    S.matrixSystem.coneFull N ↔ 6+2*TargetIndex J.T E.ProdP ≤ N := by
  rw [S.matrixSystem.cone_iff _ hN,S.matrixSystem_graph,S.matrixSystem_inputs]
  exact S.finite_prime_threshold E C cover hr hb N

theorem matrixSystem_locallyReachable (E : PrimeData J) (C : S.SafePrivate E) (cover : S.Covers)
    (hr : S.nr+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP)
    (hb : S.nb+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP) : S.matrixSystem.LocallyReachable := by
  refine ⟨6+2*TargetIndex J.T E.ProdP, by omega, ?_⟩
  exact (S.matrixSystem_cone_threshold E C cover hr hb _ (by omega)).2 (Nat.le_refl _)

theorem matrixSystem_lri (E : PrimeData J) (C : S.SafePrivate E) (cover : S.Covers)
    (hr : S.nr+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP)
    (hb : S.nb+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP)
    (h : S.matrixSystem.LocallyReachable) :
    S.matrixSystem.lri h = 6+2*TargetIndex J.T E.ProdP := by
  obtain ⟨hpos,hcone⟩ := S.matrixSystem.lri_spec h
  have h₁ := (S.matrixSystem_cone_threshold E C cover hr hb _ hpos).1 hcone
  have hp : 0 < 6+2*TargetIndex J.T E.ProdP := by omega
  have h₂ := S.matrixSystem.lri_min h _ hp ((S.matrixSystem_cone_threshold E C cover hr hb _ hp).2 (Nat.le_refl _))
  omega

end ILR.G2Pinned.Design.Routing

#print axioms ILR.G2Pinned.Design.Routing.matrixSystem
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_B1
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_B2
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_graph
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_inputs
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_cone_threshold
#print axioms ILR.G2Pinned.Design.Routing.matrixSystem_lri

