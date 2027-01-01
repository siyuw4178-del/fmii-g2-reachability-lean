
import G2Jan01PinnedBouquet

/-! W1's exact main branches on separate physical states. -/
namespace ILR.G2Pinned

structure Design where
  q : Nat
  a : Fin q → Nat
  r : Fin q → Nat
  b : Fin q → Nat
  A : Nat
  T : Nat
  m : Nat
  hA : 0 < A
  hAm : A ≤ m
  hm : 10 ≤ m
  ha : ∀ q', 2 ≤ a q'
  hr : ∀ q', 1 ≤ r q'
  hb : ∀ q', 2 ≤ b q'
  hua : ∀ q', a q'+1 ≤ m
  hvb : ∀ q', r q'+b q' ≤ m
  gate : (x : Fin A) → (i : Fin q) → BNode (a i) (r i) (b i) → Prop

namespace Design
def D (J : Design) : Nat := (J.m+2)*(J.m+2) + 2*J.T + 20

theorem expandD (J : Design) :
    J.D = J.m*(J.m+1) + 3*J.m + 2*J.T + 24 := by
  unfold D
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_succ]
  omega

theorem small_ltD (J : Design) : J.m < J.D := by
  rw [J.expandD]
  omega
theorem mask_ltD (J : Design) : 2*J.T+4 < J.D := by
  rw [J.expandD]
  omega

abbrev Flower (J : Design) (i : Fin J.q) := BNode (J.a i) (J.r i) (J.b i)

inductive Payload (J : Design) where
  | c0
  | c1
  | target
  | feed (i : Fin J.A)
  | mask (i : Fin (3+2*J.T))
  | flower (i : Fin J.q) (w : J.Flower i)

variable (J : Design)
def firstF : J.Payload := .feed ⟨0,J.hA⟩
def firstM : J.Payload := .mask ⟨0,by omega⟩

/-- The mask word after the first blue entrance is BR(RB)^T. -/
def maskIsRed (i : Nat) : Prop := i = 1 ∨ (2 ≤ i ∧ i%2 = 0)

inductive R : J.Payload → J.Payload → Prop where
  | clock : R .c0 .c1
  | feed {i j : Fin J.A} : j.val = i.val+1 → R (.feed i) (.feed j)
  | mask {i j : Fin (3+2*J.T)} : j.val = i.val+1 → maskIsRed i.val → R (.mask i) (.mask j)
  | flower {i : Fin J.q} {v w : J.Flower i} : BNode.red v w → R (.flower i v) (.flower i w)

inductive B : J.Payload → J.Payload → Prop where
  | lap : B .c1 .c0
  | finish : B .c0 .target
  | load {x : Fin J.A} {i : Fin J.q} {v : J.Flower i} : J.gate x i v → B (.feed x) (.flower i v)
  | mask {i j : Fin (3+2*J.T)} : j.val = i.val+1 → ¬ maskIsRed i.val → B (.mask i) (.mask j)
  | flower {i : Fin J.q} {v w : J.Flower i} : BNode.blue v w → B (.flower i v) (.flower i w)

def clockCoordinates (x y : Nat) : J.Payload → Prop
  | .c0 => y = x
  | .c1 => x = y+1
  | .target => y = x+1
  | _ => False

theorem clock_paths {w : J.Payload} {x y : Nat}
    (h : Path J.R J.B .c0 x y w) : J.clockCoordinates x y w := by
  induction h with
  | nil => rfl
  | red _ he ih =>
    cases he <;> simp [clockCoordinates] at ih ⊢ <;> omega
  | blue _ he ih =>
    cases he <;> simp [clockCoordinates] at ih ⊢ <;> omega

theorem clock_cycle : Path J.R J.B .c0 1 1 .c0 :=
  (Path.nil.red R.clock).blue B.lap

theorem target_reaches (t : Nat) : Path J.R J.B .c0 t (t+1) .target := by
  simpa only [Nat.one_mul] using (J.clock_cycle.repeat_loop t).blue B.finish

def feedCoordinates (x y : Nat) : J.Payload → Prop
  | .feed i => x = i.val ∧ y = 0
  | .flower q v =>
    ∃ (i : Fin J.A) (e : J.Flower q) (p z : Nat), J.gate i q e ∧
      Path BNode.red BNode.blue e p z v ∧ x = i.val+p ∧ y = z+1
  | _ => False

theorem feed_paths {w : J.Payload} {x y : Nat}
    (h : Path J.R J.B J.firstF x y w) : J.feedCoordinates x y w := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | red _ he ih =>
    cases he with
    | clock => exact False.elim ih
    | feed he =>
      obtain ⟨hx,hy⟩ := ih
      exact ⟨by omega,hy⟩
    | mask => exact False.elim ih
    | flower he =>
      obtain ⟨i,e,p,z,gate,ph,hx,hy⟩ := ih
      exact ⟨i,e,p+1,z,gate,ph.red he,by omega,hy⟩
  | blue _ he ih =>
    cases he with
    | lap => exact False.elim ih
    | finish => exact False.elim ih
    | mask => exact False.elim ih
    | load g =>
      obtain ⟨hx,hy⟩ := ih
      exact ⟨_,_,0,0,g,.nil,by omega,by omega⟩
    | flower he =>
      obtain ⟨i,e,p,z,g,ph,hx,hy⟩ := ih
      exact ⟨i,e,p,z+1,g,ph.blue he,hx,by omega⟩

theorem feed_reaches (i : Fin J.A) : Path J.R J.B J.firstF i.val 0 (.feed i) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => exact .nil
  | succ i ih => exact (ih (by omega)).red (.feed rfl)

theorem bouquet_inclusion {i : Fin J.q} {v w : J.Flower i} {x y : Nat}
    (h : Path BNode.red BNode.blue v x y w) :
    Path J.R J.B (.flower i v) x y (.flower i w) :=
  h.map (Payload.flower i) (fun _ _ h => .flower h) (fun _ _ h => .flower h)

theorem load_reaches {i : Fin J.A} {q : Fin J.q} {e v : J.Flower q} {x y : Nat}
    (h : J.gate i q e) (p : Path BNode.red BNode.blue e x y v) :
    Path J.R J.B J.firstF (i.val+x) (y+1) (.flower q v) := by
  have hc := (J.feed_reaches i).blue (.load h)
  simpa only [Nat.add_comm 1] using hc.join (J.bouquet_inclusion p)

def flowerCoordinates (i : Fin J.q) (e : J.Flower i) (x y : Nat) :
    J.Payload → Prop
  | .flower q w => ∃ h : i = q, Path BNode.red BNode.blue (h ▸ e) x y w
  | _ => False

theorem flower_paths {i : Fin J.q} {e : J.Flower i} {w : J.Payload} {x y : Nat}
    (h : Path J.R J.B (.flower i e) x y w) : J.flowerCoordinates i e x y w := by
  induction h with
  | nil => exact ⟨rfl,.nil⟩
  | red _ he ih =>
    cases he with
    | clock => exact False.elim ih
    | feed => exact False.elim ih
    | mask => exact False.elim ih
    | flower he =>
      obtain ⟨h,p⟩ := ih
      exact ⟨h,p.red he⟩
  | blue _ he ih =>
    cases he with
    | lap => exact False.elim ih
    | finish => exact False.elim ih
    | load => exact False.elim ih
    | mask => exact False.elim ih
    | flower he =>
      obtain ⟨h,p⟩ := ih
      exact ⟨h,p.blue he⟩

def maskCoordinates (i : Fin (3+2*J.T)) (x y : Nat) : J.Payload → Prop
  | .mask j => j.val = i.val+x+y
  | _ => False

theorem mask_paths {i : Fin (3+2*J.T)} {w : J.Payload} {x y : Nat}
    (h : Path J.R J.B (.mask i) x y w) : J.maskCoordinates i x y w := by
  induction h with
  | nil => rfl
  | red _ he ih =>
    cases he with
    | clock => exact False.elim ih
    | feed => exact False.elim ih
    | flower => exact False.elim ih
    | mask ht _ =>
      dsimp [maskCoordinates] at ih ⊢
      omega
  | blue _ he ih =>
    cases he with
    | lap => exact False.elim ih
    | finish => exact False.elim ih
    | load => exact False.elim ih
    | flower => exact False.elim ih
    | mask ht _ =>
      dsimp [maskCoordinates] at ih ⊢
      omega

theorem mask_path_budget {i : Fin (3+2*J.T)} {w : J.Payload} {x y : Nat}
    (h : Path J.R J.B (.mask i) x y w) : x+y ≤ 2*J.T+2 := by
  have hh := J.mask_paths h
  cases w <;> try contradiction
  rename_i j
  have hj := j.isLt
  dsimp [maskCoordinates] at hh
  omega

theorem mask_y_zero {w : J.Payload} {x : Nat} (h : Path J.R J.B J.firstM x 0 w) :
    x = 0 ∧ w = J.firstM := by
  have aux : ∀ (w : J.Payload) x y, Path J.R J.B J.firstM x y w →
      y = 0 → x = 0 ∧ w = J.firstM := by
    intro v x y hp
    induction hp with
    | nil => exact fun _ => ⟨rfl,rfl⟩
    | red _ he ih =>
      intro hy
      obtain ⟨_,rfl⟩ := ih hy
      cases he with
      | mask _ hd => simp [maskIsRed] at hd
    | blue _ he ih => omega
  exact aux w x 0 h rfl

theorem mask_at_diagonal (t : Nat) (ht : t ≤ J.T) :
    Path J.R J.B J.firstM (t+1) (t+1)
      (.mask ⟨2+2*t,by omega⟩) := by
  induction t with
  | zero =>
    have h1 : Path J.R J.B J.firstM 0 1 (.mask ⟨1,by omega⟩) :=
      Path.nil.blue (B.mask rfl (by simp [maskIsRed]))
    exact h1.red (R.mask rfl (by simp [maskIsRed]))
  | succ k ih =>
    have h0 := ih (by omega)
    have h1 : Path J.R J.B J.firstM (k+2) (k+1) (.mask ⟨3+2*k,by omega⟩) :=
      h0.red (R.mask (by change 3+2*k = (2+2*k)+1; omega)
        (by change maskIsRed (2+2*k); simp [maskIsRed]))
    exact h1.blue (B.mask (by change 2+2*(k+1) = (3+2*k)+1; omega)
      (by change ¬maskIsRed (3+2*k); simp [maskIsRed]; omega))

/-- A mask point, entered privately, has a length-one physical run. -/
def maskRedRun (i : Fin (3+2*J.T)) (hc : maskIsRed i.val) : Run J.R J.B where
  len := 1
  pos := by omega
  item _ := .mask i
  noSwitch _ _ h := by cases h with | mask _ hb => exact hb hc
  next _ hi _ := by omega

def maskBlueRun (i : Fin (3+2*J.T)) (hc : ¬maskIsRed i.val) : Run J.B J.R where
  len := 1
  pos := by omega
  item _ := .mask i
  noSwitch _ _ h := by cases h with | mask _ hb => exact hc hb
  next _ hi _ := by omega

def flowerRedRun (i : Fin J.q) (C : Run (@BNode.red (J.a i) (J.r i) (J.b i)) BNode.blue) :
    Run J.R J.B where
  len := C.len
  pos := C.pos
  item k := .flower i (C.item k)
  noSwitch k _ h := by cases h with | flower hb => exact C.noSwitch k _ hb
  next k hk w := by
    constructor
    · intro h
      cases h with
      | flower he => exact congrArg (Payload.flower i) ((C.next k hk _).1 he)
    · rintro rfl
      exact .flower ((C.next k hk _).2 rfl)

def flowerBlueRun (i : Fin J.q) (C : Run (@BNode.blue (J.a i) (J.r i) (J.b i)) BNode.red) :
    Run J.B J.R where
  len := C.len
  pos := C.pos
  item k := .flower i (C.item k)
  noSwitch k _ h := by cases h with | flower hr => exact C.noSwitch k _ hr
  next k hk w := by
    constructor
    · intro h
      cases h with
      | flower he => exact congrArg (Payload.flower i) ((C.next k hk _).1 he)
    · rintro rfl
      exact .flower ((C.next k hk _).2 rfl)

/-- Nonprivate main branches cannot contribute to a thin-far lane cell. -/
theorem main_excludes_thin_far (s : J.Payload) {x y r b : Nat} {w : J.Payload}
    (src : (s = .c0 ∧ x = 3 ∧ y = 1) ∨ (s = J.firstF ∧ x = 6 ∧ y = 1) ∨
      (s = J.firstM ∧ x = 2 ∧ y = 1))
    (p : Path J.R J.B s r b w) :
    (x+r ≤ J.m → y+b < J.D) ∧ (y+b ≤ J.m → x+r < J.D) := by
  rcases src with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h := J.clock_paths p
    rw [J.expandD]
    cases w <;> dsimp [clockCoordinates] at h <;> (first | contradiction | constructor <;> intro hh <;> omega)
  · have h := J.feed_paths p
    rw [J.expandD]
    cases w <;> dsimp [feedCoordinates] at h <;> try contradiction
    · obtain ⟨hx,hy⟩ := h
      rename_i k
      have hk := k.isLt
      have hm := J.hAm
      omega
    case flower q v =>
      obtain ⟨i,e,p',z,_,ph,hx,hy⟩ := h
      have hh := BNode.path_mixed_bound (J.hb q) (by have := J.hua q; omega) (J.hvb q) ph
      have hk := i.isLt
      have hm := J.hAm
      constructor
      · intro hr
        have hmul := Nat.mul_le_mul_left J.m (show p'+1 ≤ J.m+1 by omega)
        omega
      · intro hs
        have hmul := Nat.mul_le_mul_left J.m (show z+1 ≤ J.m+1 by omega)
        omega
  · have hm := J.mask_path_budget p
    rw [J.expandD]
    omega

end Design
end ILR.G2Pinned

#print axioms ILR.G2Pinned.Design.clock_paths
#print axioms ILR.G2Pinned.Design.target_reaches
#print axioms ILR.G2Pinned.Design.feed_paths
#print axioms ILR.G2Pinned.Design.load_reaches
#print axioms ILR.G2Pinned.Design.flower_paths
#print axioms ILR.G2Pinned.Design.mask_path_budget
#print axioms ILR.G2Pinned.Design.mask_y_zero
#print axioms ILR.G2Pinned.Design.mask_at_diagonal
#print axioms ILR.G2Pinned.Design.maskRedRun
#print axioms ILR.G2Pinned.Design.maskBlueRun
#print axioms ILR.G2Pinned.Design.flowerRedRun
#print axioms ILR.G2Pinned.Design.flowerBlueRun
#print axioms ILR.G2Pinned.Design.main_excludes_thin_far

