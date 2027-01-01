import G2Jan01SparseStateRestrictions
import Mathlib.Data.Finset.Card

namespace ILR.G2Jan01.Sparse

/-! The exact W1 §4 bridge. Old vertices are left indices, while the
right indices are z (0), paid chain (1..pad), c0 (pad+1) and one spine
node per old nonclock block (pad+2+i). Red from A1 to z is the only
old→new edge; z is a sink. Blue from c0→z and c_{i+1}→port_i, plus
the single paid red chain, are the only new edges. -/
structure BridgeData (n k pad : Nat) where
  clockExit : Fin n
  port : Fin k → Fin n

def extraN (k pad : Nat) := k+pad+2

def extraRed (k pad : Nat) (u v : Fin (extraN k pad)) : Bool :=
  decide (0<u.val ∧ v.val=u.val+1)

def extraBlue (k pad : Nat) (u v : Fin (extraN k pad)) : Bool :=
  decide (u.val=pad+1 ∧ v.val=0)

noncomputable def toPort (D : BridgeData n k pad) (u : Fin (extraN k pad)) (v : Fin n) : Bool := by
  classical exact decide (∃ i : Fin k, u.val=pad+2+i.val ∧ D.port i=v)

noncomputable def bridgeGraph (G : Graph n) (D : BridgeData n k pad) : Graph (n+extraN k pad) :=
  ⟨fun u v => Fin.addCases
    (fun a => Fin.addCases (G.red a) (fun b => decide (a=D.clockExit ∧ b.val=0)) v)
    (fun a => Fin.addCases (fun _ => false) (extraRed k pad a) v) u,
   fun u v => Fin.addCases
    (fun a => Fin.addCases (G.blue a) (fun _ => false) v)
    (fun a => Fin.addCases (toPort D a) (extraBlue k pad a) v) u⟩

@[simp] theorem bridge_red_LL (G : Graph n) (D : BridgeData n k pad) (u v : Fin n) :
    (bridgeGraph G D).red (u.castAdd (extraN k pad)) (v.castAdd (extraN k pad))=G.red u v := by simp [bridgeGraph]
@[simp] theorem bridge_red_LR (G : Graph n) (D : BridgeData n k pad) (u : Fin n) (v : Fin (extraN k pad)) :
    (bridgeGraph G D).red (u.castAdd (extraN k pad)) (v.natAdd n)=decide (u=D.clockExit ∧ v.val=0) := by simp [bridgeGraph,Fin.addCases_right]
@[simp] theorem bridge_red_RL (G : Graph n) (D : BridgeData n k pad) (u : Fin (extraN k pad)) (v : Fin n) :
    (bridgeGraph G D).red (u.natAdd n) (v.castAdd (extraN k pad))=false := by simp [bridgeGraph,Fin.addCases_right]
@[simp] theorem bridge_red_RR (G : Graph n) (D : BridgeData n k pad) (u v : Fin (extraN k pad)) :
    (bridgeGraph G D).red (u.natAdd n) (v.natAdd n)=extraRed k pad u v := by simp [bridgeGraph,Fin.addCases_right]
@[simp] theorem bridge_blue_LL (G : Graph n) (D : BridgeData n k pad) (u v : Fin n) :
    (bridgeGraph G D).blue (u.castAdd (extraN k pad)) (v.castAdd (extraN k pad))=G.blue u v := by simp [bridgeGraph]
@[simp] theorem bridge_blue_LR (G : Graph n) (D : BridgeData n k pad) (u : Fin n) (v : Fin (extraN k pad)) :
    (bridgeGraph G D).blue (u.castAdd (extraN k pad)) (v.natAdd n)=false := by simp [bridgeGraph,Fin.addCases_right]
@[simp] theorem bridge_blue_RL (G : Graph n) (D : BridgeData n k pad) (u : Fin (extraN k pad)) (v : Fin n) :
    (bridgeGraph G D).blue (u.natAdd n) (v.castAdd (extraN k pad))=toPort D u v := by simp [bridgeGraph,Fin.addCases_right]
@[simp] theorem bridge_blue_RR (G : Graph n) (D : BridgeData n k pad) (u v : Fin (extraN k pad)) :
    (bridgeGraph G D).blue (u.natAdd n) (v.natAdd n)=extraBlue k pad u v := by simp [bridgeGraph,Fin.addCases_right]

theorem toPort_iff (D : BridgeData n k pad) (u : Fin (extraN k pad)) (v : Fin n) :
    toPort D u v=true ↔ ∃ i : Fin k, u.val=pad+2+i.val ∧ D.port i=v := by
  classical simp [toPort]

/-- Old roots cannot enter the spine or the padding chain. The only
additional walk possible from those roots ends at z via the red exit. -/
theorem bridge_walk_reflect (G : Graph n) (D : BridgeData n k pad) (U : Support n)
    {i j : Nat} {v : Fin (n+extraN k pad)}
    (h : Walk (bridgeGraph G D) (joinSupport U (fun _ => false)) i j v) :
    Fin.addCases (fun u => Walk G U i j u)
      (fun z => z.val=0 ∧ ∃ i0, i=i0+1 ∧ Walk G U i0 j D.clockExit) v := by
  induction h with
  | @start v hv =>
    rcases fin_join_cases v with ⟨u,rfl⟩|⟨u,rfl⟩
    · simpa using (Walk.start (G := G) (U := U) (by simpa using hv : U u=true))
    · simp at hv
  | @red i j u v hw he ih =>
    rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp only [Fin.addCases_left] at ih ⊢
      exact Walk.red ih (by simpa using he)
    · simp only [Fin.addCases_left,Fin.addCases_right] at ih ⊢
      simp at he
      obtain ⟨e,z⟩ := he
      subst a
      exact ⟨z,i,rfl,ih⟩
    · simp at he
    · simp only [Fin.addCases_right] at ih ⊢
      simp [extraRed] at he
      omega
  | @blue i j u v hw he ih =>
    rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp only [Fin.addCases_left] at ih ⊢
      exact Walk.blue ih (by simpa using he)
    · simp at he
    · simp only [Fin.addCases_right] at ih
      simp only [bridge_blue_RL,toPort_iff] at he
      obtain ⟨i,hi,_⟩ := he
      omega
    · simp only [Fin.addCases_right] at ih ⊢
      simp [extraBlue] at he
      omega

theorem bridge_walk_lift (G : Graph n) (D : BridgeData n k pad) (U : Support n)
    {i j : Nat} {v : Fin n} (h : Walk G U i j v) :
    Walk (bridgeGraph G D) (joinSupport U (fun _=>false)) i j (v.castAdd (extraN k pad)) := by
  induction h with
  | start hv => exact Walk.start (by simpa using hv)
  | red _ he ih => exact Walk.red ih (by simpa using he)
  | blue _ he ih => exact Walk.blue ih (by simpa using he)

theorem bridge_input_left_exact (G : Graph n) (D : BridgeData n k pad) (U : InputSupport n)
    (i j : Nat) (v : Fin n) :
    inputSet (bridgeGraph G D) (joinInput U (emptyInput (extraN k pad))) i j (v.castAdd (extraN k pad))=
      inputSet G U i j v := by
  apply Bool.eq_iff_iff.mpr
  rw [inputSet_iff_walk,inputSet_iff_walk]
  constructor
  · intro h
    cases h with
    | red wr => exact InputWalk.red (by simpa using bridge_walk_reflect G D U.red wr)
    | blue wb => exact InputWalk.blue (by simpa using bridge_walk_reflect G D U.blue wb)
  · intro h
    cases h with
    | red wr => exact InputWalk.red (bridge_walk_lift G D U.red wr)
    | blue wb => exact InputWalk.blue (bridge_walk_lift G D U.blue wb)

theorem bridge_input_right_exit (G : Graph n) (D : BridgeData n k pad) (U : InputSupport n)
    (i j : Nat) (v : Fin (extraN k pad))
    (hit : inputSet (bridgeGraph G D) (joinInput U (emptyInput (extraN k pad))) i j (v.natAdd n)=true) :
    v.val=0 ∧ ∃ i0, i=i0+1 ∧ inputSet G U i0 j D.clockExit=true := by
  obtain hw := (inputSet_iff_walk _ _ _ _ _).mp hit
  cases hw with
  | red wr =>
    have h := bridge_walk_reflect G D U.red wr
    simp only [Fin.addCases_right] at h
    obtain ⟨z,i0,eq,ho⟩ := h
    exact ⟨z,i0+1,by omega,(inputSet_iff_walk G U _ _ _).mpr (InputWalk.red ho)⟩
  | blue wb =>
    have h := bridge_walk_reflect G D U.blue wb
    simp only [Fin.addCases_right] at h
    obtain ⟨z,i0,eq,ho⟩ := h
    exact ⟨z,i0,eq,(inputSet_iff_walk G U _ _ _).mpr (InputWalk.blue ho)⟩

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.bridge_walk_reflect
#print axioms ILR.G2Jan01.Sparse.bridge_input_left_exact
#print axioms ILR.G2Jan01.Sparse.bridge_input_right_exit

