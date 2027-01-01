import G2Jan01StrictClockMaskIsolation
import G2Jan01StrictClockMaskPolygon
import G2Jan01StrictRootReach

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {base T pad : Nat}

theorem bounded_nontarget_witness (hb : 4≤base) (v : Fin (cost base T pad)) (ne : v≠target) :
    ∃ x y : Nat,y≤3 ∧ (x=0→y=0) ∧ x+y+1≤cost base T pad ∧ IsPoint (inputSet (graph base T pad) (inputs base T pad 0) (x+1) y) v := by
  by_cases hi : v.val≤2
  · have hit : Info base T pad v.val v.val 0 := by
      unfold Info
      split_ifs <;> omega
    refine ⟨v.val,0,by omega,by simp,by unfold cost maskStart;omega,point_of_info hb hit ?_⟩
    intro w hw
    exact Fin.ext (pure_red_unique hb hw hit)
  by_cases h3 : v.val=3
  · have eq : v=a1 := Fin.ext h3
    subst v
    refine ⟨2,1,by omega,by simp,by unfold cost maskStart;omega,point_of_info hb (by simp [Info]) ?_⟩
    intro w hw
    exact (clock_initial_unique hb w).1 hw
  by_cases h4 : v.val=4
  · have eq : v=a0 := Fin.ext h4
    subst v
    refine ⟨2,2,by omega,by simp,by unfold cost maskStart;omega,point_of_info hb (by simp [Info]) ?_⟩
    intro w hw
    exact (clock_initial_unique hb w).2 hw
  have h5 : v.val≠5 := fun e=>ne (Fin.ext e)
  by_cases sp : v.val<maskStart base T pad
  · have hv : 6≤v.val := by omega
    have hit := (info_spine_iff hv sp).mpr (show v.val-3=v.val-3 ∧ (0:Nat)=0 from ⟨rfl,rfl⟩)
    refine ⟨v.val-3,0,by omega,by simp,by have := v.isLt;omega,point_of_info hb hit ?_⟩
    intro w hw
    exact Fin.ext (pure_red_unique hb hw hit)
  · let z := v.val-maskStart base T pad
    have hz : z<4+2*T := by have := v.isLt;unfold cost at *;dsimp [z];omega
    have eq : maskNode (base:=base) (T:=T) (pad:=pad) z hz=v := Fin.ext (by dsimp [maskNode,node,z];omega)
    by_cases small : z<3
    · have hit : Info base T pad v.val 1 (z+1) := by
        apply (info_mask_iff hb (by omega)).mpr
        change MaskInfo base T z 1 (z+1)
        exact Or.inl ⟨by simp [mr,small],by simp [mb,small]⟩
      refine ⟨1,z+1,by omega,by simp,by unfold cost maskStart;omega,point_of_info hb hit ?_⟩
      intro w hw
      have e := mask_first_three hb small w hw
      apply Fin.ext
      dsimp [z] at e
      omega
    · obtain ⟨x,y,hx,hy,hy2,iso⟩ := private_witness (pad:=pad) hb (by omega) hz
      rw [eq] at iso
      have hit := (input_exact hb x y v).mp iso.hit
      obtain ⟨hu,k,kt,le,hr,hb'⟩ := private_info_only hb hx ⟨hy,hy2⟩ hit
      have diff := mask_private_diff le
      refine ⟨x,y,by omega,?_,?_,iso⟩
      · intro e;omega
      · unfold cost maskStart;omega


/-- Every actual early-block path has either a positive red coordinate,
or is the root itself. No central path has excess blue >3. -/
theorem quiet_not_central (hb : 4≤base) {v x y : Nat} (pos : 0<y)
    (quiet : x=0 ∨ x+3<y) : ¬Info base T pad v x y := by
  intro hit
  by_cases hm : maskStart base T pad≤v
  · rcases (info_mask_iff hb hm).mp hit with ⟨a,b⟩|⟨k,kt,le,a,b⟩
    · have mrpos : 0<mr (v-maskStart base T pad) := by unfold mr;split <;> omega
      by_cases h3 : 3≤v-maskStart base T pad
      · have := mr_mb_balance h3;omega
      · unfold mr at a
        unfold mb at b
        split_ifs at a b <;> omega
    · have diff := mask_private_diff le
      omega
  · unfold Info at hit
    split_ifs at hit <;> first | contradiction | omega

theorem central_reaches_all (hb : 4≤base) (v : Fin (cost base T pad)) :
    ∃ x y,Walk (graph base T pad) (single root) x y v := by
  by_cases eq : v=target
  · subst v
    exact ⟨2,3,clock_target 0⟩
  · obtain ⟨x,y,iso⟩ := every_nontarget_witness hb v eq
    exact ⟨x,y,actual_walk_complete hb ((input_exact hb x y v).mp iso.hit)⟩

theorem central_weak_connected (hb : 4≤base) : WeaklyConnected (graph base T pad) := by
  intro u v
  obtain ⟨x,y,hp⟩ := central_reaches_all hb u
  obtain ⟨a,b,hq⟩ := central_reaches_all hb v
  obtain ⟨r,p,h0,tr,_,_⟩ := Walk.exists_trace hp
  obtain ⟨s,q,h1,ts,_,_⟩ := Walk.exists_trace hq
  have r0 : r=root := by simpa [single] using h0
  have s0 : s=root := by simpa [single] using h1
  subst r
  subst s
  exact .trans (weak_symm (trace_weak tr)) (trace_weak ts)

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.bounded_nontarget_witness
#print axioms ILR.G2Jan01.Strict.ClockMask.quiet_not_central
#print axioms ILR.G2Jan01.Strict.ClockMask.central_weak_connected

