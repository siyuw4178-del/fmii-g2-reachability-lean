import G2Jan01StrictCore

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton
variable {n : Nat} {G : Graph n}

theorem packingBound_one {k : Nat} (h : PackingBound G k) (le : k≤1) :
    PackingAtMostOne G := by
  intro u v p q hp hq
  by_contra hn
  let C : Circle G := ⟨u,p,hp⟩
  let D : Circle G := ⟨v,q,hq⟩
  have disj : ([C,D] : List (Circle G)).Pairwise (fun A B=>¬Adj A B) := by
    simpa [Adj,C,D,CirclesMeet] using hn
  have e := h [C,D] disj
  simp at e
  omega

theorem packingBound_two {k : Nat} (h : PackingBound G k) (le : k≤2) :
    PackingAtMostTwo G := by
  intro u v w p q r hp hq hr
  by_contra hn
  simp only [not_or] at hn
  let C : Circle G := ⟨u,p,hp⟩
  let D : Circle G := ⟨v,q,hq⟩
  let E : Circle G := ⟨w,r,hr⟩
  have disj : ([C,D,E] : List (Circle G)).Pairwise (fun A B=>¬Adj A B) := by
    simpa [Adj,C,D,E] using And.intro (And.intro hn.1 hn.2.1) hn.2.2
  have e := h [C,D,E] disj
  simp at e
  omega

theorem pinned_packing_one_lri (S : FMII.System n 1) (h : S.LocallyReachable)
    (pack : PackingBound S.graph k) (le : k≤1) (np : 0<n) :
    S.lri h≤n := by
  have e := packing_one_locally_reachable_n S.graph S.inputs np (packingBound_one pack le)
    (graph_locally_reachable S h)
  exact S.lri_min h _ np ((S.cone_iff _ np).mpr e)

theorem pinned_feedback_one_lri (S : FMII.System n 1) (h : S.LocallyReachable)
    (fb : FeedbackBound S.graph k) (le : k≤1) (np : 0<n) :
    S.lri h≤n :=
  pinned_packing_one_lri S h (feedback_packing _ k fb) le np

theorem pinned_packing_two_lri (S : FMII.System n 1) (h : S.LocallyReachable)
    (pack : PackingBound S.graph k) (le : k≤2) (np : 0<n) :
    S.lri h≤cubicCap n := by
  have e := packing_two_locally_reachable_cubic S.graph S.inputs np (packingBound_two pack le)
    (graph_locally_reachable S h)
  exact S.lri_min h _ e.1 ((S.cone_iff _ e.1).mpr e)

theorem pinned_feedback_two_lri (S : FMII.System n 1) (h : S.LocallyReachable)
    (fb : FeedbackBound S.graph k) (le : k≤2) (np : 0<n) :
    S.lri h≤cubicCap n :=
  pinned_packing_two_lri S h (feedback_packing _ k fb) le np

theorem chain_no_cycle (n : Nat) (C : Circle (redChain n)) : False := by
  have e := (red_chain_trace C.simple.2.1).1
  have pos := C.simple.1
  omega

theorem chain_ClassA (n : Nat) : ClassA (redChain n) := by
  intro x y p _ _ _ _ _ C D _ _
  exact False.elim (chain_no_cycle n C)

theorem chain_zero_packing (n : Nat) : PackingBound (redChain n) 0 := by
  intro cs _
  cases cs with
  | nil => simp
  | cons C cs => exact False.elim (chain_no_cycle n C)

theorem chain_zero_feedback (n : Nat) : FeedbackBound (redChain n) 0 := by
  refine ⟨∅,by simp,?_⟩
  intro u p hp
  exact False.elim (chain_no_cycle n ⟨u,p,hp⟩)

theorem chain_restrained (n : Nat) : Restrained (redChain n) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w a b
    apply Fin.ext
    simp [redChain] at a b
    omega
  · intro v u w a b
    apply Fin.ext
    simp [redChain] at a b
    omega
  · intro u v w a _
    simp [redChain] at a
  · intro v u w a _
    simp [redChain] at a
  · intro v iR iB oR oB er eb fr fb
    simp [redChain] at eb

theorem chain_weak_root (np : 0<n) (v : Fin n) :
    WeakReach (redChain n) ⟨0,np⟩ v := by
  have aux : ∀ t:Nat,∀ (lt : t<n),WeakReach (redChain n) ⟨0,np⟩ ⟨t,lt⟩ := by
    intro t
    induction t with
    | zero => intro lt; exact .refl _
    | succ t ih =>
      intro lt
      let u : Fin n := ⟨t,by omega⟩
      have a := ih u.isLt
      have edge : UndirEdge (redChain n) u ⟨t+1,lt⟩ := by
        exact Or.inl (by simp [redChain,u])
      exact .trans a (.edge edge)
  exact aux v.val v.isLt

theorem chain_connected (np : 0<n) : WeaklyConnected (redChain n) := by
  intro u v
  exact .trans (weak_symm (chain_weak_root np u)) (chain_weak_root np v)

def chainFan (n : Nat) : FanPath (redChain n) where
  key := Fin.val
  inj := Fin.val_injective
  bound := Fin.isLt
  edge := by
    intro u v h
    simp [UndirEdge,redChain] at h
    rcases h with e|e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))

theorem chain_certified (np : 0<n) : StrictGraphCertified (redChain n) := by
  have h := (restrained_iff_numeric _).1 (chain_restrained n)
  let F := chainFan n
  refine ⟨⟨chain_ClassA n,chain_connected np,h.1,h.2⟩,⟨fan_polygon F⟩,?_⟩
  exact ⟨fanCertificate F np,fan_vertex_cover F,fan_edge_cover F⟩

/-- Literal same-n nonnegative real FM-II matrix realization, no auxiliary
route vertices and no private extra input channels. -/
noncomputable def chainSystem (n : Nat) : FMII.System n 1 where
  A₁ v u := if u.val+1=v.val then 1 else 0
  A₂ _ _ := 0
  B₁ v _ := if v.val=0 then 1 else 0
  B₂ _ _ := 0
  A₁_nonneg v u := by split <;> norm_num
  A₂_nonneg v u := by norm_num
  B₁_nonneg v i := by split <;> norm_num
  B₂_nonneg v i := by norm_num

theorem chain_system_graph (n : Nat) : (chainSystem n).graph=redChain n := by
  have r : (chainSystem n).graph.red=(redChain n).red := by
    funext u v
    by_cases e : u.val+1=v.val <;> simp [FMII.System.graph,chainSystem,redChain,e]
  have b : (chainSystem n).graph.blue=(redChain n).blue := by
    funext u v
    simp [FMII.System.graph,chainSystem,redChain]
  cases h₁ : (chainSystem n).graph
  cases h₂ : redChain n
  rw [h₁,h₂] at r b
  simp at r b
  subst_vars
  rfl

theorem chain_system_input (n : Nat) : (chainSystem n).inputs=redChainInputs n := by
  funext i
  change (⟨_,_⟩ : InputSupport n)=redChainInput n
  unfold redChainInput
  congr 1
  · funext v
    by_cases e : v.val=0 <;> simp [FMII.support,chainSystem,e]
  · funext v
    simp [FMII.support,chainSystem]

theorem chain_system_certified (np : 0<n) : StrictSystemCertified (chainSystem n) := by
  refine ⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,?_⟩
  rw [chain_system_graph]
  exact chain_certified np

theorem chain_matrix_cone_iff (np : 0<n) (N : Nat) (hp : 0<N) :
    (chainSystem n).coneFull N↔n≤N := by
  rw [(chainSystem n).cone_iff N hp,chain_system_graph,chain_system_input]
  exact red_chain_reachable_iff np

theorem chain_matrix_reachable (np : 0<n) : (chainSystem n).LocallyReachable :=
  ⟨n,np,(chain_matrix_cone_iff np n np).2 le_rfl⟩

theorem chain_matrix_lri (np : 0<n) (h : (chainSystem n).LocallyReachable) :
    (chainSystem n).lri h=n := by
  apply le_antisymm
  · exact (chainSystem n).lri_min h n np ((chain_matrix_cone_iff np n np).2 le_rfl)
  · obtain ⟨hp,hh⟩ := (chainSystem n).lri_spec h
    exact (chain_matrix_cone_iff np _ hp).1 hh

theorem strict_chain_witness (np : 0<n) (k : Nat) :
    ∃ (S : FMII.System n 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ PackingBound S.graph k ∧ FeedbackBound S.graph k ∧ S.lri h=n := by
  refine ⟨chainSystem n,chain_matrix_reachable np,chain_system_certified np,?_,?_,chain_matrix_lri np _⟩
  · rw [chain_system_graph]
    intro l disj
    exact (chain_zero_packing n l disj).trans (Nat.zero_le k)
  · rw [chain_system_graph]
    obtain ⟨H,sz,hit⟩ := chain_zero_feedback n
    exact ⟨H,sz.trans (Nat.zero_le k),hit⟩

/-- The k=0,1 extremum is exactly n in the simultaneously restricted
certified class. The upper holds even without these restrictions. -/
theorem strict_small_k_exact (np : 0<n) (k : Nat) (le : k≤1) :
    (∀ (S : FMII.System n 1) (h : S.LocallyReachable),
      StrictSystemCertified S → PackingBound S.graph k → S.lri h≤n) ∧
    (∀ (S : FMII.System n 1) (h : S.LocallyReachable),
      StrictSystemCertified S → FeedbackBound S.graph k → S.lri h≤n) ∧
    (∃ (S : FMII.System n 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ PackingBound S.graph k ∧ FeedbackBound S.graph k ∧ S.lri h=n) :=
  ⟨fun S h _ pack=>pinned_packing_one_lri S h pack le np,
   fun S h _ fb=>pinned_feedback_one_lri S h fb le np,strict_chain_witness np k⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.packingBound_one
#print axioms ILR.G2Jan01.Strict.packingBound_two
#print axioms ILR.G2Jan01.Strict.pinned_packing_two_lri
#print axioms ILR.G2Jan01.Strict.pinned_feedback_two_lri
#print axioms ILR.G2Jan01.Strict.chain_certified
#print axioms ILR.G2Jan01.Strict.chain_matrix_lri
#print axioms ILR.G2Jan01.Strict.strict_chain_witness
#print axioms ILR.G2Jan01.Strict.strict_small_k_exact

