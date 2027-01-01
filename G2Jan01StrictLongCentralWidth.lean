import G2Jan01StrictLongCentralPolygon

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X : Nat}
set_option maxHeartbeats 0

def mainFan (d X : Nat) : ActiveFan (cost d X) where
  active v := v.val≤d ∨ 3*d+2≤v.val
  key v := if v.val≤d then v.val else v.val-(2*d+1)
  inj := by
    intro u v hu hv e
    apply Fin.ext
    split_ifs at e <;> omega
  bound := by
    intro v h
    have := v.isLt
    split <;> omega

def clockFan (d X : Nat) : ActiveFan (cost d X) where
  active v := d+1≤v.val ∧ v.val≤3*d
  key v := v.val-(d+1)
  inj := by
    intro u v hu hv e
    apply Fin.ext
    omega
  bound := by
    intro v h
    have := v.isLt
    omega

def pVertex (d X : Nat) : Fin (cost d X) := ⟨d,by unfold cost;omega⟩
def aVertex (d X : Nat) : Fin (cost d X) := ⟨d+1,by unfold cost;omega⟩
def exitVertex (d X : Nat) : Fin (cost d X) := ⟨2*d,by unfold cost;omega⟩

def AdjFan (F : ActiveFan N) (u v : Fin N) : Prop :=
  F.active u ∧ F.active v ∧ (F.key u=0 ∨ F.key v=0 ∨ F.key u+1=F.key v ∨ F.key v+1=F.key u)

theorem fan_edges (hd : 3≤d) (u v : Fin (cost d X)) (h : UndirEdge (graph d X) u v) :
    AdjFan (mainFan d X) u v ∨ AdjFan (clockFan d X) u v ∨
      (u=pVertex d X ∧ v=aVertex d X) ∨ (v=pVertex d X ∧ u=aVertex d X) ∨
      (u=exitVertex d X ∧ v=target) ∨ (v=exitVertex d X ∧ u=target) := by
  unfold UndirEdge at h
  simp only [AdjFan,mainFan,clockFan,Fin.ext_iff,pVertex,aVertex,exitVertex,Fin.val_mk]
  rcases h with h|h|h|h
  · rw [actual_red] at h
    unfold R at h
    rcases h with h|h|h|h|h|h <;> split_ifs <;> omega
  · rw [actual_blue] at h
    unfold B at h
    rcases h with h|h|h|h|h|h|h|h <;> split_ifs <;> omega
  · rw [actual_red] at h
    unfold R at h
    rcases h with h|h|h|h|h|h <;> split_ifs <;> omega
  · rw [actual_blue] at h
    unfold B at h
    rcases h with h|h|h|h|h|h|h|h <;> split_ifs <;> omega

/-- Actual central width-two via the main outer cycle+address tail,
the literal clock cycle and its single exit leaf. Two explicit tree
bridges link those true-state bag paths. -/
theorem width_two_certified (hd : 3≤d) : WidthTwoCertified (graph d X) := by
  have pos : 0<cost d X := by unfold cost;omega
  let M := activeCertificate (mainFan d X) pos
  let C := activeCertificate (clockFan d X) pos
  have hm : M.has (pVertex d X) := (active_has _ pos _).mpr (by simp [mainFan,pVertex])
  have hc : C.has (aVertex d X) := (active_has _ pos _).mpr (by simp [clockFan,aVertex];omega)
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := hc
  have disj : ∀ v,M.has v→¬C.has v := by
    intro v h g
    have m := (active_has (mainFan d X) pos v).mp h
    have c := (active_has (clockFan d X) pos v).mp g
    simp [mainFan] at m
    simp [clockFan] at c
    omega
  obtain ⟨B,hasB,edgesB,bridgeB⟩ := attach_bridge_certificate M C (pVertex d X) (aVertex d X) i j hi hj disj
  have hx : B.has (exitVertex d X) :=
    (hasB _).mpr (Or.inr ((active_has (clockFan d X) pos _).mpr (by simp [clockFan,exitVertex];omega)))
  obtain ⟨k,hk⟩ := hx
  let T := bridgeBag (target (d:=d) (X:=X)) target
  have ht : target∈T.bags ⟨0,by change 0<1;decide⟩ := by simp [T,bridgeBag]
  have disj2 : ∀ v,B.has v→¬T.has v := by
    intro v h g
    obtain ⟨j,hj⟩ := g
    have e : v=target := by simpa [T,bridgeBag] using hj
    subst v
    rcases (hasB _).mp h with h|h
    · have t := (active_has (mainFan d X) pos target).mp h
      simp [mainFan] at t
      omega
    · have t := (active_has (clockFan d X) pos target).mp h
      simp [clockFan] at t <;> omega
  obtain ⟨W,hasW,edgesW,bridgeW⟩ := attach_bridge_certificate B T (exitVertex d X) target k
    ⟨0,by change 0<1;decide⟩ hk ht disj2
  refine ⟨W,?_,?_⟩
  · intro v
    apply (hasW v).mpr
    by_cases e : v=target
    · subst v
      exact Or.inr ⟨⟨0,by change 0<1;decide⟩,ht⟩
    · left
      apply (hasB v).mpr
      by_cases h : v.val≤d ∨ 3*d+2≤v.val
      · exact Or.inl ((active_has (mainFan d X) pos v).mpr h)
      · right
        apply (active_has (clockFan d X) pos v).mpr
        have nt : v.val≠3*d+1 := fun q=>e (Fin.ext q)
        change d+1≤v.val ∧ v.val≤3*d
        omega
  · intro u v he
    rcases fan_edges hd u v he with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edgesW _ _ (Or.inl (edgesB _ _ (Or.inl (active_edges _ pos _ _ e.1 e.2.1 e.2.2))))
    · exact edgesW _ _ (Or.inl (edgesB _ _ (Or.inr (active_edges _ pos _ _ e.1 e.2.1 e.2.2))))
    · exact edgesW _ _ (Or.inl bridgeB)
    · obtain ⟨j,hu,hv⟩ := bridgeB
      exact edgesW _ _ (Or.inl ⟨j,hv,hu⟩)
    · exact bridgeW
    · obtain ⟨j,hu,hv⟩ := bridgeW
      exact ⟨j,hv,hu⟩

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.fan_edges
#print axioms ILR.G2Jan01.Strict.LongCentral.width_two_certified

