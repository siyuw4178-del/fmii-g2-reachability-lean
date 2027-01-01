import G2Jan01StrictClockMaskComplete

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01
variable {base T pad : Nat}

theorem mr_mb_total (z : Nat) : mr z+mb z=z+2 := by
  unfold mr mb
  split_ifs <;> omega

theorem mb_pos (z : Nat) : 0<mb z := by unfold mb;split <;> omega

theorem mr_mb_balance {z : Nat} (h : 3≤z) : mr z≤mb z ∧ mb z≤mr z+1 := by
  unfold mr mb
  split_ifs <;> omega

theorem maskEntry_ge (k : Nat) : 3≤maskEntry k := by unfold maskEntry;split <;> omega

theorem mask_private_diff {k z : Nat} (le : maskEntry k≤z) :
    (mr z-mr (maskEntry k))≤(mb z-mb (maskEntry k))+1 ∧
    (mb z-mb (maskEntry k))≤(mr z-mr (maskEntry k))+1 := by
  have he := maskEntry_ge k
  have mz := mr_mb_balance (show 3≤z by omega)
  have me := mr_mb_balance he
  have moR := mr_mono le
  have moB := mb_mono le
  omega

theorem mask_normal_on_target (z t : Nat) : mr z=2+t ∧ mb z=3+t ↔ z=2*t+3 := by
  constructor
  · intro h
    have tot := mr_mb_total z
    omega
  · rintro rfl
    unfold mr mb
    split_ifs <;> omega

theorem mask_target_info (hb : 4≤base) (z t : Nat) :
    MaskInfo base T z (2+t) (3+t) ↔ z=2*t+3 := by
  constructor
  · intro h
    rcases h with ⟨a,b⟩|⟨k,kt,le,a,b⟩
    · exact (mask_normal_on_target z t).mp ⟨a.symm,b.symm⟩
    · have diff := mask_private_diff le
      omega
  · intro eq
    obtain ⟨a,b⟩ := (mask_normal_on_target z t).mpr eq
    exact Or.inl ⟨a.symm,b.symm⟩

/-- Entire actual clock-mask block support on the target line; the
physical private ports do not create a hidden late competitor. -/
theorem target_line_exact (hb : 4≤base) (v : Fin (cost base T pad)) (t : Nat) :
    Info base T pad v.val (2+t) (3+t) ↔
      v.val=5 ∨ (t≤T ∧ v.val=maskStart base T pad+2*t+3) := by
  by_cases h : maskStart base T pad≤v.val
  · rw [info_mask_iff hb h,mask_target_info hb]
    have fit := v.isLt
    unfold cost maskStart at *
    omega
  · unfold Info
    split_ifs <;> unfold maskStart at * <;> omega

theorem point_of_info (hb : 4≤base) {s : Fin (cost base T pad)} {x y : Nat}
    (hit : Info base T pad s.val x y)
    (unique : ∀ v : Fin (cost base T pad),Info base T pad v.val x y→v=s) :
    IsPoint (inputSet (graph base T pad) (inputs base T pad 0) (x+1) y) s := by
  intro v
  apply Bool.eq_iff_iff.mpr
  rw [input_exact hb]
  simp only [single,decide_eq_true_eq]
  exact ⟨unique v,fun e=>e ▸ hit⟩

theorem target_isolated_exact (hb : 4≤base) (t : Nat) :
    IsPoint (inputSet (graph base T pad) (inputs base T pad 0) (2+t+1) (3+t)) target ↔ T<t := by
  constructor
  · intro iso
    by_contra! late
    have fit : 2*t+3<4+2*T := by omega
    let v : Fin (cost base T pad) := maskNode (2*t+3) fit
    have hv := (target_line_exact hb v t).mpr (Or.inr ⟨late,by rfl⟩)
    have hit := (input_exact hb _ _ v).mpr hv
    rw [iso v] at hit
    have eq : v=target := by simpa [single] using hit
    have ev : maskStart base T pad+2*t+3=5 := congrArg Fin.val eq
    unfold maskStart at ev
    omega
  · intro late
    apply point_of_info hb ((target_line_exact hb target t).mpr (Or.inl rfl))
    intro v h
    rcases (target_line_exact hb v t).mp h with e|⟨le,e⟩
    · exact Fin.ext e
    · omega

theorem pure_red_info (hb : 4≤base) {v x : Nat} (h : Info base T pad v x 0) :
    (v≤2 ∧ x=v) ∨ (6≤v ∧ v<maskStart base T pad ∧ x=v-3) := by
  by_cases mask : maskStart base T pad≤v
  · obtain ⟨a,b⟩|⟨k,kt,le,a,b⟩ := (info_mask_iff hb mask).mp h
    · have h := mb_pos (v-maskStart base T pad);omega
    · omega
  · by_cases hv : 6≤v
    · have hs : v<maskStart base T pad := by omega
      have r := (info_spine_iff hv hs).mp h
      exact Or.inr ⟨hv,hs,r.1⟩
    · have bound : v≤5 := by omega
      interval_cases v <;> simp [Info] at h ⊢ <;> omega

theorem pure_red_unique (hb : 4≤base) {u v x : Nat}
    (h : Info base T pad u x 0) (g : Info base T pad v x 0) : u=v := by
  have a := pure_red_info hb h
  have b := pure_red_info hb g
  omega

theorem small_normal_mask {z : Nat} (h : mb z≤2) : mr z=1 := by
  unfold mr mb at *
  split_ifs at * <;> omega

theorem clock_initial_unique (hb : 4≤base) (v : Fin (cost base T pad)) :
    (Info base T pad v.val 2 1→v=a1) ∧ (Info base T pad v.val 2 2→v=a0) := by
  constructor <;> intro h <;> apply Fin.ext
  · change v.val=3
    by_cases mask : maskStart base T pad≤v.val
    · rcases (info_mask_iff hb mask).mp h with ⟨a,b⟩|⟨k,kt,le,a,b⟩
      · have h := small_normal_mask (show mb (v.val-maskStart base T pad)≤2 by omega)
        omega
      · omega
    · unfold Info at h
      split_ifs at h <;> first | contradiction | omega
  · change v.val=4
    by_cases mask : maskStart base T pad≤v.val
    · rcases (info_mask_iff hb mask).mp h with ⟨a,b⟩|⟨k,kt,le,a,b⟩
      · have h := small_normal_mask (show mb (v.val-maskStart base T pad)≤2 by omega)
        omega
      · omega
    · unfold Info at h
      split_ifs at h <;> first | contradiction | omega

theorem mask_first_three (hb : 4≤base) {z : Nat} (hz : z<3) (v : Fin (cost base T pad))
    (h : Info base T pad v.val 1 (z+1)) : v.val=maskStart base T pad+z := by
  by_cases mask : maskStart base T pad≤v.val
  · rcases (info_mask_iff hb mask).mp h with ⟨a,b⟩|⟨k,kt,le,a,b⟩
    · have tot := mr_mb_total (v.val-maskStart base T pad)
      omega
    · omega
  · unfold Info at h
    split_ifs at h <;> first | contradiction | omega

theorem private_info_only (hb : 4≤base) {v x y : Nat} (hx : base≤x)
    (hy : 1≤y ∧ y≤2) (info : Info base T pad v x y) :
    maskStart base T pad≤v ∧ ∃ k≤T,maskEntry k≤v-maskStart base T pad ∧
      x=base+4*k+(mr (v-maskStart base T pad)-mr (maskEntry k)) ∧
      y=1+(mb (v-maskStart base T pad)-mb (maskEntry k)) := by
  by_cases mask : maskStart base T pad≤v
  · rcases (info_mask_iff hb mask).mp info with ⟨a,b⟩|h
    · have small := small_normal_mask (show mb (v-maskStart base T pad)≤2 by omega)
      omega
    · exact ⟨mask,h⟩
  · unfold Info at info
    split_ifs at info <;> first | contradiction | omega

theorem private_mask_same_port (hb : 4≤base) {z k a y : Nat}
    (h : maskEntry a≤z) (hx : base+4*k=base+4*a+(mr z-mr (maskEntry a)))
    (hy : y=1+(mb z-mb (maskEntry a))) (small : y≤2) : a=k := by
  have diff := mask_private_diff h
  omega

theorem private_coordinate_unique (hb : 4≤base) {u v k y : Nat} (hy : 1≤y ∧ y≤2)
    (h : Info base T pad u (base+4*k) y) (g : Info base T pad v (base+4*k) y) : u=v := by
  obtain ⟨us,a,ah,ale,ar,ab⟩ := private_info_only hb (by omega) hy h
  obtain ⟨vs,b,bt,ble,br,bb⟩ := private_info_only hb (by omega) hy g
  have aEq := private_mask_same_port hb ale ar ab hy.2
  have bEq := private_mask_same_port hb ble br bb hy.2
  subst a
  subst b
  have ur := mr_mono ale
  have ub := mb_mono ale
  have vr := mr_mono ble
  have vb := mb_mono ble
  have uTotal := mr_mb_total (u-maskStart base T pad)
  have vTotal := mr_mb_total (v-maskStart base T pad)
  omega

theorem entry_partition {T z : Nat} (lo : 3≤z) (hi : z<4+2*T) :
    ∃ k≤T,z=maskEntry k ∨ (0<k ∧ z=maskEntry k+1) := by
  by_cases h : z=3
  · exact ⟨0,by omega,Or.inl (by simp [h,maskEntry])⟩
  let k := (z-2)/2
  have hp : 0<k := by dsimp [k];omega
  have kt : k≤T := by dsimp [k];omega
  refine ⟨k,kt,?_⟩
  simp only [maskEntry,if_neg (Nat.ne_of_gt hp)]
  dsimp [k] at *
  omega

theorem private_witness (hb : 4≤base) {z : Nat} (lo : 3≤z) (fit : z<4+2*T) :
    ∃ x y : Nat,base≤x ∧ 1≤y ∧ y≤2 ∧
      IsPoint (inputSet (graph base T pad) (inputs base T pad 0) (x+1) y) (maskNode z fit) := by
  obtain ⟨k,kt,cases⟩ := entry_partition lo fit
  have hv : maskStart base T pad≤(maskNode (base:=base) (T:=T) (pad:=pad) z fit).val := by
    change maskStart base T pad≤maskStart base T pad+z
    omega
  rcases cases with eq|⟨kp,eq⟩
  · refine ⟨base+4*k,1,by omega,by omega,by omega,?_⟩
    apply point_of_info hb
    · apply (info_mask_iff hb hv).mpr
      change MaskInfo base T (maskStart base T pad+z-maskStart base T pad) (base+4*k) 1
      rw [Nat.add_sub_cancel_left,eq]
      exact Or.inr ⟨k,kt,le_rfl,by simp,by simp⟩
    · intro v h
      apply Fin.ext
      apply private_coordinate_unique hb (k:=k) (y:=1) (by omega) h
      apply (info_mask_iff hb hv).mpr
      change MaskInfo base T (maskStart base T pad+z-maskStart base T pad) (base+4*k) 1
      rw [Nat.add_sub_cancel_left,eq]
      exact Or.inr ⟨k,kt,le_rfl,by simp,by simp⟩
  · have noRed : ¬redMask (maskEntry k+1) := by
      unfold maskEntry redMask
      simp [Nat.ne_of_gt kp]
      omega
    obtain ⟨a,b⟩ := mb_step noRed
    have hinfo : Info base T pad (maskNode (base:=base) (T:=T) (pad:=pad) z fit).val (base+4*k) 2 := by
      apply (info_mask_iff hb hv).mpr
      change MaskInfo base T (maskStart base T pad+z-maskStart base T pad) (base+4*k) 2
      rw [Nat.add_sub_cancel_left,eq]
      refine Or.inr ⟨k,kt,by omega,?_,?_⟩
      · simp [a]
      · omega
    refine ⟨base+4*k,2,by omega,by omega,by omega,point_of_info hb hinfo ?_⟩
    intro v h
    exact Fin.ext (private_coordinate_unique hb (k:=k) (y:=2) (by omega) h hinfo)

theorem every_nontarget_witness (hb : 4≤base) (v : Fin (cost base T pad)) (ne : v≠target) :
    ∃ x y : Nat,IsPoint (inputSet (graph base T pad) (inputs base T pad 0) (x+1) y) v := by
  by_cases hi : v.val≤2
  · have hit : Info base T pad v.val v.val 0 := by
      unfold Info
      split_ifs <;> omega
    refine ⟨v.val,0,point_of_info hb hit ?_⟩
    intro w hw
    exact Fin.ext (pure_red_unique hb hw hit)
  by_cases h3 : v.val=3
  · have eq : v=a1 := Fin.ext h3
    subst v
    refine ⟨2,1,point_of_info hb (by simp [Info]) ?_⟩
    intro w hw
    exact (clock_initial_unique hb w).1 hw
  by_cases h4 : v.val=4
  · have eq : v=a0 := Fin.ext h4
    subst v
    refine ⟨2,2,point_of_info hb (by simp [Info]) ?_⟩
    intro w hw
    exact (clock_initial_unique hb w).2 hw
  have h5 : v.val≠5 := fun e=>ne (Fin.ext e)
  by_cases sp : v.val<maskStart base T pad
  · have hv : 6≤v.val := by omega
    have hit := (info_spine_iff hv sp).mpr (show v.val-3=v.val-3 ∧ (0:Nat)=0 from ⟨rfl,rfl⟩)
    refine ⟨v.val-3,0,point_of_info hb hit ?_⟩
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
      refine ⟨1,z+1,point_of_info hb hit ?_⟩
      intro w hw
      have e := mask_first_three hb small w hw
      apply Fin.ext
      dsimp [z] at e
      omega
    · obtain ⟨x,y,_,_,_,iso⟩ := private_witness (pad:=pad) hb (by omega) hz
      rw [eq] at iso
      exact ⟨x,y,iso⟩

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.target_line_exact
#print axioms ILR.G2Jan01.Strict.ClockMask.target_isolated_exact
#print axioms ILR.G2Jan01.Strict.ClockMask.private_coordinate_unique
#print axioms ILR.G2Jan01.Strict.ClockMask.every_nontarget_witness

