import G2Jan01SparseTopologyMap

namespace ILR.G2Jan01.Sparse

def thetaBlockAt : (As : List ThetaSpec) → Fin As.length → PhysicalBlock (Fin (appendComponents (As.map ThetaSpec.component)).size)
  | [],i => Fin.elim0 i
  | S::As,i =>
    Fin.cases ((block_from_fan (thetaFan S) (by have := (thetaPort2 S).isLt; omega) (thetaPort2 S)).map
        (leftEmb S.component.size (appendComponents (As.map ThetaSpec.component)).size))
      (fun j => (thetaBlockAt As j).map (rightEmb S.component.size (appendComponents (As.map ThetaSpec.component)).size)) i

theorem thetaBlockAt_anchor (As : List ThetaSpec) (i : Fin As.length) :
    (thetaBlockAt As i).anchor=thetaPort As i := by
  induction As with
  | nil => exact Fin.elim0 i
  | cons S As ih =>
    rcases Fin.eq_zero_or_eq_succ i with h|⟨j,h⟩
    · rw [h]; rfl
    · rw [h]
      simp only [thetaBlockAt,thetaPort,Fin.cases_succ,PhysicalBlock.map,rightEmb]
      exact congrArg (Fin.natAdd S.component.size) (ih j)

theorem thetaBlock_cover (As : List ThetaSpec) :
    blockCover (appendComponents (As.map ThetaSpec.component)).graph (List.ofFn (thetaBlockAt As)) := by
  induction As with
  | nil =>
    refine ⟨by simp [List.ofFn],fun v => Fin.elim0 v,fun u => Fin.elim0 u⟩
  | cons S As ih =>
    have h := joined_block_cover S.component.graph (appendComponents (As.map ThetaSpec.component)).graph
      [block_from_fan (thetaFan S) (by have := (thetaPort2 S).isLt; omega) (thetaPort2 S)]
      (List.ofFn (thetaBlockAt As))
      (fan_block_cover (thetaFan S) _ (thetaPort2 S)) ih
    rw [List.ofFn_succ]
    simpa only [thetaBlockAt,Fin.cases_zero,Fin.cases_succ,List.map_ofFn,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,Function.comp_apply] using h

def nonclockBlockAt (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    Fin (As.length+1)→PhysicalBlock (Fin (nonclock As T 0).size) :=
  Fin.cases ((block_from_fan (maskFan T) (by omega) (maskPort T pos)).map
    (leftEmb (2*T) ((appendComponents (As.map ThetaSpec.component)).size+0)))
    (fun i => ((thetaBlockAt As i).map (leftEmb (appendComponents (As.map ThetaSpec.component)).size 0)).map
      (rightEmb (2*T) ((appendComponents (As.map ThetaSpec.component)).size+0)))

theorem nonclockBlockAt_anchor (As : List ThetaSpec) (T : Nat) (pos : 0<T) (i : Fin (As.length+1)) :
    (nonclockBlockAt As T pos i).anchor=nonclockPort As T pos i := by
  rcases Fin.eq_zero_or_eq_succ i with h|⟨j,h⟩
  · rw [h]; rfl
  · rw [h]
    simp only [nonclockBlockAt,nonclockPort,Fin.cases_succ,PhysicalBlock.map,leftEmb,rightEmb]
    exact congrArg (fun v => (v.castAdd 0).natAdd (2*T)) (thetaBlockAt_anchor As j)

theorem nonclockBlock_cover (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    blockCover (nonclock As T 0).graph (List.ofFn (nonclockBlockAt As T pos)) := by
  have empty : blockCover (paidPad 0).graph [] := ⟨by simp,fun v => Fin.elim0 v,fun u => Fin.elim0 u⟩
  have h := joined_block_cover (appendComponents (As.map ThetaSpec.component)).graph (paidPad 0).graph
    (List.ofFn (thetaBlockAt As)) [] (thetaBlock_cover As) empty
  have h' := joined_block_cover (maskGraph T) (joinGraph (appendComponents (As.map ThetaSpec.component)).graph (paidPad 0).graph)
    [block_from_fan (maskFan T) (by omega) (maskPort T pos)] _ (fan_block_cover (maskFan T) (by omega) (maskPort T pos)) h
  rw [List.ofFn_succ]
  simpa only [nonclockBlockAt,Fin.cases_zero,Fin.cases_succ,List.map_ofFn,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.append_nil,Function.comp_apply] using h'

def oldBlockAt (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    Fin ((As.length+1)+1) → PhysicalBlock (Fin (oldN As T)) :=
  Fin.cases ((block_from_fan clockFan (by decide) (1:Fin 3)).map (leftEmb 3 ((nonclock As T 0).size)))
    (fun i => (nonclockBlockAt As T pos i).map (rightEmb 3 ((nonclock As T 0).size)))

theorem oldBlockAt_anchor_zero (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    (oldBlockAt As T pos 0).anchor=(actualBridgeData As T pad pos).clockExit := rfl

theorem oldBlockAt_anchor_succ (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) (i : Fin (As.length+1)) :
    (oldBlockAt As T pos i.succ).anchor=(actualBridgeData As T pad pos).port i := by
  simp only [oldBlockAt,Fin.cases_succ,PhysicalBlock.map,rightEmb,actualBridgeData]
  exact congrArg (Fin.natAdd 3) (nonclockBlockAt_anchor As T pos i)

theorem oldBlock_cover (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    blockCover (sparseGraph As T 0) (List.ofFn (oldBlockAt As T pos)) := by
  have h := joined_block_cover clockGraph (nonclock As T 0).graph
    [block_from_fan clockFan (by decide) (1:Fin 3)] (List.ofFn (nonclockBlockAt As T pos))
    (fan_block_cover clockFan (by decide) (1:Fin 3)) (nonclockBlock_cover As T pos)
  rw [List.ofFn_succ]
  simpa only [oldBlockAt,Fin.cases_zero,Fin.cases_succ,List.map_ofFn,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,Function.comp_apply] using h

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.thetaBlock_cover
#print axioms ILR.G2Jan01.Sparse.oldBlock_cover
#print axioms ILR.G2Jan01.Sparse.oldBlockAt_anchor_succ

