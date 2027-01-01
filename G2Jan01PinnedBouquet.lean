
import G2Jan01PinnedCore

/-! The five runs are on the vertices of the actual two-circle bouquet.
No phase labels or quotient vertices are used. -/
namespace ILR.G2Pinned

inductive BNode (a r b : Nat) where
  | hub
  | u (i : Fin a)
  | v (j : Fin (r+b-1))

namespace BNode
variable {a r b : Nat}

def red : BNode a r b → BNode a r b → Prop
  | .hub, .u i => i.val = 0
  | .hub, .v j => j.val = 0
  | .u i, .u j => j.val = i.val+1
  | .v i, .v j => j.val = i.val+1 ∧ i.val+2 ≤ r
  | _, _ => False

def blue : BNode a r b → BNode a r b → Prop
  | .u i, .hub => i.val+1 = a
  | .v i, .hub => i.val+1 = r+b-1
  | .v i, .v j => j.val = i.val+1 ∧ r ≤ i.val+1
  | _, _ => False

def labels : Labels (BNode a r b) (1+(a+(r+b-1))) where
  toFin
    | .hub => Fin.castAdd (a+(r+b-1)) (⟨0,by omega⟩ : Fin 1)
    | .u i => Fin.natAdd 1 (Fin.castAdd (r+b-1) i)
    | .v i => Fin.natAdd 1 (Fin.natAdd a i)
  ofFin := Fin.addCases (fun _ => .hub) (Fin.addCases BNode.u BNode.v)
  from_to w := by cases w <;> simp [Fin.addCases_left,Fin.addCases_right]
  to_from i := by
    refine Fin.addCases ?_ (Fin.addCases ?_ ?_) i
    · intro j
      have j0 : j = (⟨0,by omega⟩ : Fin 1) := Fin.ext (by have := j.isLt; omega)
      subst j
      simp [Fin.addCases_left]
    · intro j
      simp [Fin.addCases_left,Fin.addCases_right]
    · intro j
      simp [Fin.addCases_right]

def redU (ha : 2 ≤ a) : Run (@red a r b) blue where
  len := a-1
  pos := by omega
  item i := .u ⟨i.val,by have := i.isLt; omega⟩
  noSwitch i w := by cases w <;> simp [blue]; have := i.isLt; omega
  next i hi w := by
    cases w <;> simp [red, BNode.u.injEq, Fin.ext_iff]

def redV (hr : 1 < r) (hb : 2 ≤ b) : Run (@red a r b) blue where
  len := r-1
  pos := by omega
  item i := .v ⟨i.val,by have := i.isLt; omega⟩
  noSwitch i w := by
    have h := i.isLt
    cases w <;> simp [blue] <;> omega
  next i hi w := by
    cases w <;> simp [red, BNode.v.injEq, Fin.ext_iff] <;> omega

def redHub : Run (@red a r b) blue where
  len := 1
  pos := by omega
  item _ := .hub
  noSwitch _ w := by cases w <;> simp [blue]
  next _ hi _ := by omega

def blueU (ha : 2 ≤ a) : Run (@blue a r b) red where
  len := 1
  pos := by omega
  item _ := .u ⟨a-1,by omega⟩
  noSwitch _ w := by
    cases w with
    | u j =>
      have hj := j.isLt
      simp [red]
      omega
    | hub => simp [red]
    | v => simp [red]
  next _ hi _ := by omega

def blueV (hr : 1 ≤ r) (hb : 2 ≤ b) : Run (@blue a r b) red where
  len := b
  pos := by omega
  item i := .v ⟨r-1+i.val,by have := i.isLt; omega⟩
  noSwitch _ w := by cases w <;> simp [red] <;> omega
  next i hi w := by
    cases w <;> simp [blue, BNode.v.injEq, Fin.ext_iff] <;> omega

/-- The hard case is the red run at the hub: it is length one and has two
red successors, neither of which is a run point at an admissible t. -/
theorem five_runs_cover (ha : 2 ≤ a) (hr : 1 ≤ r) (hb : 2 ≤ b)
    (w : BNode a r b) :
    (∃ i, (redU ha).item i = w) ∨
    (∃ h : 1 < r, ∃ i, (redV h hb).item i = w) ∨
    (∃ i, redHub.item i = w) ∨
    (∃ i, (blueU ha).item i = w) ∨
    (∃ i, (blueV hr hb).item i = w) := by
  cases w with
  | hub => exact Or.inr (Or.inr (Or.inl ⟨⟨0,by change 0 < 1; omega⟩,rfl⟩))
  | u i =>
    have hi := i.isLt
    by_cases h : i.val < a-1
    · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
    · right; right; right; left
      refine ⟨⟨0,by change 0 < 1; omega⟩,?_⟩
      apply congrArg BNode.u
      apply Fin.ext
      change a-1 = i.val
      omega
  | v j =>
    have hj := j.isLt
    by_cases h : j.val < r-1
    · right; left
      exact ⟨by omega,⟨j.val,h⟩,rfl⟩
    · right; right; right; right
      refine ⟨⟨j.val-(r-1),by change j.val-(r-1) < b; omega⟩,?_⟩
      apply congrArg BNode.v
      apply Fin.ext
      change r-1+(j.val-(r-1)) = j.val
      omega

def rLevel : BNode a r b → Nat
  | .hub => 0
  | .u i => i.val+1
  | .v i => i.val+1

def bLevel : BNode a r b → Nat
  | .hub => b
  | .u _ => 0
  | .v i => i.val+1-r

theorem rLevel_bound {m : Nat} (ha : a ≤ m) (hrb : r+b ≤ m)
    (w : BNode a r b) : rLevel w ≤ m := by
  cases w with
  | hub => simp [rLevel]
  | u i => simp [rLevel]; have := i.isLt; omega
  | v j => simp [rLevel]; have := j.isLt; omega

theorem bLevel_bound {m : Nat} (hb : b ≤ m)
    (w : BNode a r b) : bLevel w ≤ m := by
  cases w with
  | hub => exact hb
  | u => simp [bLevel]
  | v j => simp [bLevel]; have := j.isLt; omega

theorem red_rLevel {p q : BNode a r b} (h : red p q) : rLevel p+1 ≤ rLevel q := by
  cases p <;> cases q <;> simp [red,rLevel] at h ⊢ <;> omega

theorem blue_bLevel (hb : 2 ≤ b) {p q : BNode a r b}
    (h : blue p q) : bLevel p+1 ≤ bLevel q := by
  cases p <;> cases q <;> simp [blue,bLevel] at h ⊢ <;> omega

/-- Actual colored-walk bound, including switching along arbitrary internal cycles. -/
theorem path_mixed_bound (hb : 2 ≤ b) {m : Nat} (ha : a ≤ m) (hrb : r+b ≤ m)
    {s v : BNode a r b} {x y : Nat} (p : Path red blue s x y v) :
    x ≤ m*(y+1) ∧ y ≤ m*(x+1) := by
  have a0 : ∀ w : BNode a r b, rLevel w ≤ m := rLevel_bound ha hrb
  have b0 : ∀ w : BNode a r b, bLevel w ≤ m := bLevel_bound (by omega)
  have inv : x + rLevel s ≤ m*y + rLevel v ∧ y + bLevel s ≤ m*x + bLevel v := by
    induction p with
    | nil => simp
    | @red x y u v _ he ih =>
      have h1 := red_rLevel he
      have h2 := b0 u
      constructor
      · omega
      · rw [Nat.mul_succ]
        omega
    | @blue x y u v _ he ih =>
      have h1 := a0 u
      have h2 := blue_bLevel hb he
      constructor
      · rw [Nat.mul_succ]
        omega
      · omega
  have h1 := a0 v
  have h2 := b0 v
  simp only [Nat.mul_succ]
  omega

def Upos (k : Nat) : BNode a r b :=
  if hk : 0 < k ∧ k ≤ a then .u ⟨k-1,by omega⟩ else .hub

def Vpos (k : Nat) : BNode a r b :=
  if hk : 0 < k ∧ k < r+b then .v ⟨k-1,by omega⟩ else .hub

@[simp] theorem Upos_zero : (@Upos a r b) 0 = .hub := by simp [Upos]
@[simp] theorem Vpos_zero : (@Vpos a r b) 0 = .hub := by simp [Vpos]
@[simp] theorem Upos_end : (@Upos a r b) (a+1) = .hub := by simp [Upos]
@[simp] theorem Vpos_end : (@Vpos a r b) (r+b) = .hub := by simp [Vpos]

theorem Upos_red {k : Nat} (h : k < a) : (@red a r b) (Upos k) (Upos (k+1)) := by
  by_cases hk : k = 0
  · subst k
    simp [Upos,red,show 1 ≤ a by omega]
  · simp [Upos,red,show 0 < k ∧ k ≤ a by omega,show 0 < k+1 ∧ k+1 ≤ a by omega]
    omega

theorem Upos_blue {k : Nat} (ha : 2 ≤ a) (h : k < a+1) (hn : ¬k<a) :
    (@blue a r b) (Upos k) (Upos (k+1)) := by
  have eq : k = a := by omega
  subst k
  rw [Upos_end]
  simp [Upos,blue,show 0 < a by omega,show a-1+1=a by omega]

theorem Vpos_red {k : Nat} (hb : 2 ≤ b) (h : k < r) :
    (@red a r b) (Vpos k) (Vpos (k+1)) := by
  by_cases hk : k = 0
  · subst k
    simp [Vpos,red,show 1 < r+b by omega]
  · simp [Vpos,red,show 0 < k ∧ k < r+b by omega,show 0 < k+1 ∧ k+1 < r+b by omega]
    omega

theorem Vpos_blue {k : Nat} (hr : 1 ≤ r) (h : k < r+b) (hn : ¬k<r) :
    (@blue a r b) (Vpos k) (Vpos (k+1)) := by
  have hk : 0 < k ∧ k < r+b := by omega
  by_cases h' : k+1 < r+b
  · simp [Vpos,blue,hk,show 0 < k+1 ∧ k+1 < r+b by omega]
    omega
  · have hk' : k+1 = r+b := by omega
    simp [Vpos,blue,hk,hk']
    omega

end BNode

theorem switched_segment {R B : P → P → Prop} (z : Nat → P) {l a : Nat}
    (hr : ∀ k, k < l → k < a → R (z k) (z (k+1)))
    (hb : ∀ k, k < l → ¬ k < a → B (z k) (z (k+1)))
    (d t : Nat) (ht : d+t ≤ l) :
    Path R B (z d) (min (d+t) a-min d a) ((d+t-a)-(d-a)) (z (d+t)) := by
  induction t with
  | zero =>
    simpa only [Nat.add_zero,Nat.sub_self] using (Path.nil : Path R B (z d) 0 0 (z d))
  | succ t ih =>
    have p := ih (by omega)
    by_cases h : d+t < a
    · have p' := p.red (hr (d+t) (by omega) h)
      have e1 : min (d+(t+1)) a-min d a = (min (d+t) a-min d a)+1 := by omega
      have e2 : (d+(t+1)-a)-(d-a) = (d+t-a)-(d-a) := by omega
      rw [e1,e2]
      exact p'
    · have p' := p.blue (hb (d+t) (by omega) h)
      have e1 : min (d+(t+1)) a-min d a = min (d+t) a-min d a := by omega
      have e2 : (d+(t+1)-a)-(d-a) = ((d+t-a)-(d-a))+1 := by omega
      rw [e1,e2]
      exact p'

namespace BNode
variable {a r b : Nat}

theorem U_segment (ha : 2 ≤ a) (d t : Nat) (h : d+t ≤ a+1) :
    Path (@red a r b) blue (Upos d) (min (d+t) a-min d a)
      ((d+t-a)-(d-a)) (Upos (d+t)) :=
  switched_segment Upos (fun _ _ hk => Upos_red hk) (fun _ hk hn => Upos_blue ha hk hn) d t h

theorem V_segment (hr : 1 ≤ r) (hb : 2 ≤ b) (d t : Nat) (h : d+t ≤ r+b) :
    Path (@red a r b) blue (Vpos d) (min (d+t) r-min d r)
      ((d+t-r)-(d-r)) (Vpos (d+t)) :=
  switched_segment Vpos (fun _ _ hk => Vpos_red hb hk) (fun _ hk hn => Vpos_blue hr hk hn) d t h

theorem genuine_U_cycle (ha : 2 ≤ a) :
    Path (@red a r b) blue .hub a 1 .hub := by
  simpa [show a + 1 - a = 1 by omega] using (@U_segment a r b ha 0 (a+1) (by omega))

theorem genuine_V_cycle (hr : 1 ≤ r) (hb : 2 ≤ b) :
    Path (@red a r b) blue .hub r b .hub := by
  simpa [show r+b-r = b by omega] using (@V_segment a r b hr hb 0 (r+b) (by omega))

theorem within_pos (w : BNode a r b) :
    (∃ k ≤ a+1, Upos k = w) ∨ (∃ k ≤ r+b, Vpos k = w) := by
  cases w with
  | hub => exact Or.inl ⟨0,by omega,Upos_zero⟩
  | u i =>
    left
    have hh := i.isLt
    refine ⟨i.val+1,by omega,?_⟩
    simp [Upos,show 0 < i.val+1 ∧ i.val+1 ≤ a by omega]
  | v j =>
    right
    have hh := j.isLt
    refine ⟨j.val+1,by omega,?_⟩
    simp [Vpos,show 0 < j.val+1 ∧ j.val+1 < r+b by omega]

theorem prefix_bounded (ha : 2 ≤ a) (hr : 1 ≤ r) (hb : 2 ≤ b)
    {m : Nat} (hua : a+1 ≤ m) (hvb : r+b ≤ m) (w : BNode a r b) :
    ∃ x y, x+y ≤ m ∧ Path red blue .hub x y w := by
  rcases within_pos w with ⟨k,hk,hw⟩ | ⟨k,hk,hw⟩
  · have hp := @U_segment a r b ha 0 k (by omega)
    simp only [Nat.zero_add,Upos_zero,Nat.min_eq_left (Nat.zero_le a),Nat.zero_sub,Nat.sub_zero,hw] at hp
    exact ⟨_,_,by omega,hp⟩
  · have hp := @V_segment a r b hr hb 0 k (by omega)
    simp only [Nat.zero_add,Vpos_zero,Nat.min_eq_left (Nat.zero_le r),Nat.zero_sub,Nat.sub_zero,hw] at hp
    exact ⟨_,_,by omega,hp⟩

theorem suffix_bounded (ha : 2 ≤ a) (hr : 1 ≤ r) (hb : 2 ≤ b)
    {m : Nat} (hua : a+1 ≤ m) (hvb : r+b ≤ m) (w : BNode a r b) :
    ∃ x y, x+y ≤ m ∧ Path red blue w x y .hub := by
  rcases within_pos w with ⟨k,hk,hw⟩ | ⟨k,hk,hw⟩
  · have hp := @U_segment a r b ha k (a+1-k) (by omega)
    have he : k+(a+1-k) = a+1 := by omega
    rw [he,Upos_end,hw] at hp
    exact ⟨_,_,by omega,hp⟩
  · have hp := @V_segment a r b hr hb k (r+b-k) (by omega)
    have he : k+(r+b-k) = r+b := by omega
    rw [he,Vpos_end,hw] at hp
    exact ⟨_,_,by omega,hp⟩

end BNode

theorem Path.repeat_loop {R B : P → P → Prop} {s : P} {u v : Nat}
    (h : Path R B s u v s) (k : Nat) : Path R B s (u*k) (v*k) s := by
  induction k with
  | zero => simpa using (Path.nil : Path R B s 0 0 s)
  | succ k ih =>
    simpa only [Nat.mul_succ] using ih.join h

end ILR.G2Pinned

#print axioms ILR.G2Pinned.BNode.five_runs_cover
#print axioms ILR.G2Pinned.BNode.redHub
#print axioms ILR.G2Pinned.BNode.labels
#print axioms ILR.G2Pinned.BNode.path_mixed_bound
#print axioms ILR.G2Pinned.BNode.genuine_U_cycle
#print axioms ILR.G2Pinned.BNode.genuine_V_cycle
#print axioms ILR.G2Pinned.BNode.prefix_bounded
#print axioms ILR.G2Pinned.BNode.suffix_bounded
#print axioms ILR.G2Pinned.Path.repeat_loop

