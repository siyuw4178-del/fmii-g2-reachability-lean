import G2Jan01StrictClockMaskCore

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01

/-- Exact counts along the normal BBBR(RB)^T early-mask path, excluding
the single actual input edge. z is the physical mask state index. -/
def mr (z : Nat) : Nat := if z<3 then 1 else 2+(z-2)/2
def mb (z : Nat) : Nat := if z<3 then z+1 else 3+(z-3)/2

theorem mr_mono {a b : Nat} (h : a≤b) : mr a≤mr b := by
  unfold mr
  split <;> split <;> omega

theorem mb_mono {a b : Nat} (h : a≤b) : mb a≤mb b := by
  unfold mb
  split <;> split <;> omega

theorem mr_step {z : Nat} (h : redMask (z+1)) :
    mr (z+1)=mr z+1 ∧ mb (z+1)=mb z := by
  unfold mr mb redMask at *
  split_ifs <;> omega

theorem mb_step {z : Nat} (h : ¬redMask (z+1)) :
    mr (z+1)=mr z ∧ mb (z+1)=mb z+1 := by
  unfold mr mb redMask at *
  split_ifs <;> omega

def MaskInfo (base T z x y : Nat) : Prop :=
    (x=mr z ∧ y=mb z) ∨
      ∃ k≤T,maskEntry k≤z ∧
        x=base+4*k+(mr z-mr (maskEntry k)) ∧
        y=1+(mb z-mb (maskEntry k))

theorem mask_red_next {z x y : Nat} (h : redMask (z+1))
    (p : MaskInfo base T z x y) : MaskInfo base T (z+1) (x+1) y := by
  obtain ⟨r,b⟩ := mr_step h
  rcases p with ⟨hr,hb⟩|⟨k,kt,le,hr,hb⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · have monoR := mr_mono le
    have monoB := mb_mono le
    exact Or.inr ⟨k,kt,by omega,by omega,by omega⟩

theorem mask_blue_next {z x y : Nat} (h : ¬redMask (z+1))
    (p : MaskInfo base T z x y) : MaskInfo base T (z+1) x (y+1) := by
  obtain ⟨r,b⟩ := mb_step h
  rcases p with ⟨hr,hb⟩|⟨k,kt,le,hr,hb⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · have monoR := mr_mono le
    have monoB := mb_mono le
    exact Or.inr ⟨k,kt,by omega,by omega,by omega⟩

/-- All possible endpoint counts for the actual central clock-mask block.
The last branch includes every true competing private-mask entry. -/
def Info (base T pad v x y : Nat) : Prop :=
  if v=0 then x=0∧y=0
  else if v=1 then x=1∧y=0
  else if v=2 then x=2∧y=0
  else if v=3 then 1≤y ∧ x=y+1
  else if v=4 then 2≤x ∧ x=y
  else if v=5 then 2≤x ∧ y=x+1
  else if v<maskStart base T pad then x=v-3∧y=0
  else MaskInfo base T (v-maskStart base T pad) x y

theorem info_spine_iff (hv : 6≤v) (hs : v<maskStart base T pad) :
    Info base T pad v x y ↔ x=v-3∧y=0 := by
  unfold Info
  simp only [if_neg (show v≠0 by omega),if_neg (show v≠1 by omega),
    if_neg (show v≠2 by omega),if_neg (show v≠3 by omega),
    if_neg (show v≠4 by omega),if_neg (show v≠5 by omega),if_pos hs]

theorem info_mask_iff (hb : 4≤base) (hv : maskStart base T pad≤v) :
    Info base T pad v x y ↔ MaskInfo base T (v-maskStart base T pad) x y := by
  have v6 : 6≤v := by unfold maskStart at hv;omega
  unfold Info
  simp only [if_neg (show v≠0 by omega),if_neg (show v≠1 by omega),
    if_neg (show v≠2 by omega),if_neg (show v≠3 by omega),
    if_neg (show v≠4 by omega),if_neg (show v≠5 by omega),if_neg (show ¬v<maskStart base T pad by omega)]

theorem info_red_step (hb : 4≤base) (q : Info base T pad u x y) (e : RedArc base T pad u v) :
    Info base T pad v (x+1) y := by
  unfold RedArc at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hu,ev,hs⟩|⟨hu,ev,hr⟩
  · simp [Info] at q ⊢; omega
  · simp [Info] at q ⊢; omega
  · simp [Info] at q ⊢; omega
  · have v6 : 6<maskStart base T pad := by unfold maskStart;omega
    have h := (info_spine_iff (v:=6) (x:=x+1) (y:=y) (by omega) v6)
    apply h.mpr
    simp [Info] at q
    omega
  · have us : u<maskStart base T pad := by omega
    have hd := (info_spine_iff hu us).mp q
    apply (info_spine_iff (v:=v) (by omega) hs).mpr
    omega
  · have hv : maskStart base T pad≤v := by omega
    have hd := (info_mask_iff hb hu).mp q
    have eq : v-maskStart base T pad=(u-maskStart base T pad)+1 := by omega
    rw [eq] at hr
    apply (info_mask_iff hb hv).mpr
    rw [eq]
    exact mask_red_next hr hd

theorem port_bounds (hb : 4≤base) (h : k≤T) :
    6≤port base k ∧ port base k<maskStart base T pad := by unfold port maskStart;omega

theorem info_blue_step (hb : 4≤base) (q : Info base T pad u x y) (e : BlueArc base T pad u v) :
    Info base T pad v x (y+1) := by
  unfold BlueArc at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hu,ev,hr⟩|⟨k,kt,rfl,rfl⟩
  · apply (info_mask_iff hb (by omega)).mpr
    simp [Info] at q
    apply Or.inl
    simp [mr,mb,q.1,q.2]
  · simp [Info] at q ⊢; omega
  · simp [Info] at q ⊢; omega
  · simp [Info] at q ⊢; omega
  · have hv : maskStart base T pad≤v := by omega
    have hd := (info_mask_iff hb hu).mp q
    have eq : v-maskStart base T pad=(u-maskStart base T pad)+1 := by omega
    rw [eq] at hr
    apply (info_mask_iff hb hv).mpr
    rw [eq]
    exact mask_blue_next hr hd
  · have h := port_bounds (T:=T) (pad:=pad) hb kt
    have hd := (info_spine_iff h.1 h.2).mp q
    apply (info_mask_iff hb (by omega)).mpr
    rw [Nat.add_sub_cancel_left]
    apply Or.inr
    refine ⟨k,kt,le_rfl,?_,?_⟩
    · unfold port at hd
      simp
      omega
    · simp [hd.2]

theorem actual_walk_sound (hb : 4≤base) {x y : Nat} {v : Fin (cost base T pad)}
    (h : Walk (graph base T pad) (single root) x y v) :
    Info base T pad v.val x y := by
  induction h with
  | @start w h =>
    have e : w=root := by simpa [single] using h
    simp [e,root,Info]
  | red _ e ih => exact info_red_step hb ih ((actual_red _ _).mp e)
  | blue _ e ih => exact info_blue_step hb ih ((actual_blue _ _).mp e)

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.actual_walk_sound

