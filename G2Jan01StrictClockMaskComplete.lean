import G2Jan01StrictClockMaskSound

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01
variable {base T pad : Nat}

abbrev node (v : Nat) (h : v<cost base T pad) : Fin (cost base T pad) := ⟨v,h⟩

theorem small_fit (v : Nat) (hv : v≤5) : v<cost base T pad := by unfold cost maskStart;omega

abbrev c0 : Fin (cost base T pad) := node 1 (small_fit 1 (by decide))
abbrev d0 : Fin (cost base T pad) := node 2 (small_fit 2 (by decide))
abbrev a1 : Fin (cost base T pad) := node 3 (small_fit 3 (by decide))
abbrev a0 : Fin (cost base T pad) := node 4 (small_fit 4 (by decide))
abbrev target : Fin (cost base T pad) := node 5 (small_fit 5 (by decide))

theorem spine_fit {v : Nat} (h : v<maskStart base T pad) : v<cost base T pad := by unfold cost;omega
theorem mask_fit {v : Nat} (h : v<4+2*T) : maskStart base T pad+v<cost base T pad := by unfold cost;omega

abbrev spineNode (v : Nat) (h : v<maskStart base T pad) : Fin (cost base T pad) := node v (spine_fit h)
abbrev maskNode (z : Nat) (h : z<4+2*T) : Fin (cost base T pad) := node (maskStart base T pad+z) (mask_fit h)

theorem start_walk : Walk (graph base T pad) (single root) 0 0 root :=
  .start (by simp [single])

theorem c_walk : Walk (graph base T pad) (single root) 1 0 c0 :=
  .red start_walk ((actual_red _ _).2 (Or.inl ⟨rfl,rfl⟩))

theorem d_walk : Walk (graph base T pad) (single root) 2 0 d0 :=
  .red c_walk ((actual_red _ _).2 (Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem clock_A1 (t : Nat) : Walk (graph base T pad) (single root) (2+t) (1+t) a1 := by
  induction t with
  | zero =>
    exact .blue d_walk ((actual_blue _ _).2 (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  | succ t ih =>
    have h := Walk.blue ih ((actual_blue a1 a0).2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    exact .red h ((actual_red a0 a1).2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))

theorem clock_A0 (t : Nat) : Walk (graph base T pad) (single root) (2+t) (2+t) a0 := by
  have h := Walk.blue (clock_A1 (base:=base) (T:=T) (pad:=pad) t)
      ((actual_blue a1 a0).2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem clock_target (t : Nat) : Walk (graph base T pad) (single root) (2+t) (3+t) target := by
  have h := Walk.blue (clock_A0 (base:=base) (T:=T) (pad:=pad) t)
      ((actual_blue a0 target).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem spine_walk (t : Nat) (h : 6+t<maskStart base T pad) :
    Walk (graph base T pad) (single root) (3+t) 0 (spineNode (6+t) h) := by
  induction t with
  | zero =>
    exact .red d_walk ((actual_red _ _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  | succ t ih =>
    have fit : 6+t<maskStart base T pad := by omega
    refine Walk.red (ih fit) ?_
    apply (actual_red _ _).2
    right;right;right;right;left
    change 6≤6+t ∧ 6+(t+1)=6+t+1 ∧ 6+(t+1)<maskStart base T pad
    exact ⟨by omega,by omega,h⟩

theorem spine_walk_value (v : Fin (cost base T pad)) (h1 : 6≤v.val) (h2 : v.val<maskStart base T pad) :
    Walk (graph base T pad) (single root) (v.val-3) 0 v := by
  have k : 6+(v.val-6)<maskStart base T pad := by omega
  have e : spineNode (base:=base) (T:=T) (pad:=pad) (6+(v.val-6)) k=v := Fin.ext (by change 6+(v.val-6)=v.val; omega)
  have p := spine_walk (v.val-6) k
  rw [e] at p
  convert p using 1 <;> omega

theorem mask_edge_red {z : Nat} (h : z+1<4+2*T) (e : redMask (z+1)) :
    (graph base T pad).red (maskNode z (by omega)) (maskNode (z+1) h)=true := by
  apply (actual_red _ _).2
  right;right;right;right;right
  change maskStart base T pad≤maskStart base T pad+z ∧
    maskStart base T pad+(z+1)=maskStart base T pad+z+1 ∧
    redMask (maskStart base T pad+(z+1)-maskStart base T pad)
  simpa only [Nat.add_sub_cancel_left] using
    (⟨by omega,by omega,e⟩ : maskStart base T pad≤maskStart base T pad+z ∧
    maskStart base T pad+(z+1)=maskStart base T pad+z+1 ∧ redMask (z+1))

theorem mask_edge_blue {z : Nat} (h : z+1<4+2*T) (e : ¬redMask (z+1)) :
    (graph base T pad).blue (maskNode z (by omega)) (maskNode (z+1) h)=true := by
  apply (actual_blue _ _).2
  right;right;right;right;left
  change maskStart base T pad≤maskStart base T pad+z ∧
    maskStart base T pad+(z+1)=maskStart base T pad+z+1 ∧
    ¬redMask (maskStart base T pad+(z+1)-maskStart base T pad)
  simpa only [Nat.add_sub_cancel_left] using
    (⟨by omega,by omega,e⟩ : maskStart base T pad≤maskStart base T pad+z ∧
    maskStart base T pad+(z+1)=maskStart base T pad+z+1 ∧ ¬redMask (z+1))

theorem mask_normal (z : Nat) (h : z<4+2*T) :
    Walk (graph base T pad) (single root) (mr z) (mb z) (maskNode z h) := by
  induction z with
  | zero =>
    change Walk (graph base T pad) _ 1 1 _
    exact .blue c_walk ((actual_blue _ _).2 (Or.inl ⟨rfl,by simp [maskNode,node]⟩))
  | succ z ih =>
    have p := ih (by omega)
    by_cases e : redMask (z+1)
    · obtain ⟨a,b⟩ := mr_step e
      rw [a,b]
      exact .red p (mask_edge_red h e)
    · obtain ⟨a,b⟩ := mb_step e
      rw [a,b]
      exact .blue p (mask_edge_blue h e)

theorem mask_port_entry (hb : 4≤base) {k : Nat} (kt : k≤T) :
    Walk (graph base T pad) (single root) (base+4*k) 1 (maskNode (maskEntry k) (entry_bound kt)) := by
  have h := port_bounds (T:=T) (pad:=pad) hb kt
  have start := spine_walk_value (spineNode (port base k) h.2) h.1 h.2
  have e : (spineNode (base:=base) (T:=T) (pad:=pad) (port base k) h.2).val-3=base+4*k := by
    change port base k-3=base+4*k
    unfold port
    omega
  rw [e] at start
  refine Walk.blue start ?_
  apply (actual_blue _ _).2
  right;right;right;right;right
  exact ⟨k,kt,rfl,rfl⟩

theorem mask_suffix (s t : Nat) (fit : s+t<4+2*T) {x y : Nat}
    (p : Walk (graph base T pad) (single root) x y (maskNode s (by omega))) :
    Walk (graph base T pad) (single root) (x+(mr (s+t)-mr s))
      (y+(mb (s+t)-mb s)) (maskNode (s+t) fit) := by
  induction t with
  | zero=> simpa using p
  | succ t ih =>
    have h : s+t<4+2*T := by omega
    have hp := ih h p
    have mR : mr s≤mr (s+t) := mr_mono (by omega)
    have mB : mb s≤mb (s+t) := mb_mono (by omega)
    by_cases e : redMask (s+t+1)
    · obtain ⟨a,b⟩ := mr_step e
      change Walk (graph base T pad) (single root) (x+(mr (s+t+1)-mr s)) (y+(mb (s+t+1)-mb s)) (maskNode (s+t+1) fit)
      rw [a,b]
      rw [show x+(mr (s+t)+1-mr s)=x+(mr (s+t)-mr s)+1 by omega]
      exact .red hp (mask_edge_red fit e)
    · obtain ⟨a,b⟩ := mb_step e
      change Walk (graph base T pad) (single root) (x+(mr (s+t+1)-mr s)) (y+(mb (s+t+1)-mb s)) (maskNode (s+t+1) fit)
      rw [a,b]
      rw [show y+(mb (s+t)+1-mb s)=y+(mb (s+t)-mb s)+1 by omega]
      exact .blue hp (mask_edge_blue fit e)

theorem mask_private (hb : 4≤base) {k z : Nat} (kt : k≤T) (le : maskEntry k≤z)
    (fit : z<4+2*T) :
    Walk (graph base T pad) (single root) (base+4*k+(mr z-mr (maskEntry k)))
      (1+(mb z-mb (maskEntry k))) (maskNode z fit) := by
  have p := mask_port_entry (pad:=pad) hb kt
  have h : maskEntry k+(z-maskEntry k)<4+2*T := by omega
  have r := mask_suffix (maskEntry k) (z-maskEntry k) h p
  have e : maskEntry k+(z-maskEntry k)=z := by omega
  simpa only [e] using r

theorem actual_walk_complete (hb : 4≤base) {x y : Nat} {v : Fin (cost base T pad)}
    (h : Info base T pad v.val x y) :
    Walk (graph base T pad) (single root) x y v := by
  by_cases h0 : v.val=0
  · have eq : v=root := Fin.ext h0
    subst v
    simp [Info] at h
    obtain ⟨rfl,rfl⟩ := h
    exact start_walk
  by_cases h1 : v.val=1
  · have eq : v=c0 := Fin.ext h1
    subst v
    simp [Info] at h
    obtain ⟨rfl,rfl⟩ := h
    exact c_walk
  by_cases h2 : v.val=2
  · have eq : v=d0 := Fin.ext h2
    subst v
    simp [Info] at h
    obtain ⟨rfl,rfl⟩ := h
    exact d_walk
  by_cases h3 : v.val=3
  · have eq : v=a1 := Fin.ext h3
    subst v
    simp [Info] at h
    have rx : x=2+(y-1) := by omega
    have ry : y=1+(y-1) := by omega
    have r := clock_A1 (base:=base) (T:=T) (pad:=pad) (y-1)
    rw [←rx,←ry] at r
    exact r
  by_cases h4 : v.val=4
  · have eq : v=a0 := Fin.ext h4
    subst v
    simp [Info] at h
    have rx : x=2+(y-2) := by omega
    have ry : y=2+(y-2) := by omega
    have r := clock_A0 (base:=base) (T:=T) (pad:=pad) (y-2)
    rw [←rx] at r
    simpa [h.2] using r
  by_cases h5 : v.val=5
  · have eq : v=target := Fin.ext h5
    subst v
    simp [Info] at h
    have rx : x=2+(x-2) := by omega
    have ry : y=3+(x-2) := by omega
    have r := clock_target (base:=base) (T:=T) (pad:=pad) (x-2)
    rw [←rx,←ry] at r
    exact r
  by_cases sp : v.val<maskStart base T pad
  · have e := (info_spine_iff (by omega) sp).mp h
    obtain ⟨rfl,rfl⟩ := e
    exact spine_walk_value v (by omega) sp
  · have hv : maskStart base T pad≤v.val := by omega
    have fit : v.val-maskStart base T pad<4+2*T := by have := v.isLt;unfold cost at *;omega
    have eq : maskNode (v.val-maskStart base T pad) fit=v := Fin.ext (by dsimp [maskNode,node];omega)
    obtain ⟨rfl,rfl⟩|⟨k,kt,le,rfl,rfl⟩ := (info_mask_iff hb hv).mp h
    · have p := mask_normal (base:=base) (pad:=pad) (v.val-maskStart base T pad) fit
      rwa [eq] at p
    · have p := mask_private (pad:=pad) hb kt le fit
      rwa [eq] at p

theorem actual_walk_exact (hb : 4≤base) (x y : Nat) (v : Fin (cost base T pad)) :
    Walk (graph base T pad) (single root) x y v ↔ Info base T pad v.val x y :=
  ⟨actual_walk_sound hb,actual_walk_complete hb⟩

theorem walk_empty {G : Graph n} {x y : Nat} {v : Fin n} (p : Walk G empty x y v) : False := by
  induction p with
  | start h=>simp [empty] at h
  | red _ _ ih=>exact ih
  | blue _ _ ih=>exact ih

theorem input_exact (hb : 4≤base) (x y : Nat) (v : Fin (cost base T pad)) :
    inputSet (graph base T pad) (inputs base T pad 0) (x+1) y v=true ↔ Info base T pad v.val x y := by
  rw [inputSet_iff_walk,←actual_walk_exact hb]
  constructor
  · intro p
    cases p with
    | red h=> exact h
    | blue h=>exact False.elim (walk_empty h)
  · intro h
    exact .red h

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.clock_target
#print axioms ILR.G2Jan01.Strict.ClockMask.mask_private
#print axioms ILR.G2Jan01.Strict.ClockMask.actual_walk_exact
#print axioms ILR.G2Jan01.Strict.ClockMask.input_exact

