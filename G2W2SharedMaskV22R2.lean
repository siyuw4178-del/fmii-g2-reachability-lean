import G2W2SharedClockV22R1

/-! Exact finite zero-mask of W2: actual directed word B R (R B)^(T-1).
Its occupied diagonal cells are exactly j=1..T, no artificial label
subtraction. Every later possible competitor is a true petal endpoint. -/
namespace ILR.G2W2SharedV22

variable {m : Nat} {D : Spec m}

def maskR (x : Nat) := if x=0 then 0 else x/2+1
def maskB (x : Nat) := x+1-maskR x

theorem mask_sum (x : Nat) : maskR x+maskB x=x+1 := by
  by_cases e : x=0 <;> simp only [maskB,maskR,e,if_true,if_false] <;> omega

private theorem mask_rstep (x : Nat) (h : maskRed x) :
    maskR (x+1)=maskR x+1 ∧ maskB (x+1)=maskB x := by
  rcases h with rfl|o
  · decide
  · have n : x≠0 := by omega
    have k : x+1≠0 := by omega
    simp only [maskR,maskB,n,k,if_false]
    omega

private theorem mask_bstep (x : Nat) (h : ¬maskRed x) :
    maskR (x+1)=maskR x ∧ maskB (x+1)=maskB x+1 := by
  have n : x≠0 := fun z => h (.inl z)
  have k : x+1≠0 := by omega
  have two : x%2≠1 := fun z => h (.inr z)
  simp only [maskR,maskB,n,k,if_false]
  omega

def MaskInfo (i j : Nat) : State D→Prop
  | .mask x => i=maskR x.val ∧ j=maskB x.val
  | _ => True

private theorem main_mask_info {i j : Nat} {v : State D} (p : Paths none i j v) : MaskInfo i j v := by
  induction p with
  | @startRed u e =>
    have h : u=.clock0 := e
    subst u
    trivial
  | startBlue h =>
    rcases h with ⟨x,_,rfl⟩|⟨x,e,rfl⟩
    · trivial
    · simp [MaskInfo,maskR,maskB,e]
  | @red i j u v _ e ih =>
    cases v <;> first | exact True.intro | skip
    rename_i y
    cases u <;> simp_all only [RedArc,MaskInfo,State.noConfusion]
    · have h1 := mask_rstep _ e.2
      exact ⟨h1.1.symm,h1.2.symm⟩
    · obtain ⟨_,bad,_⟩ := e
      cases bad
  | @blue i j u v _ e ih =>
    cases v <;> first | exact True.intro | skip
    rename_i y
    cases u <;> simp_all only [BlueArc,MaskInfo,State.noConfusion]
    · have h1 := mask_bstep _ e.2
      exact ⟨h1.1.symm,h1.2.symm⟩
    · obtain ⟨_,bad,_⟩ := e
      cases bad

private theorem mask_paths (D : Spec m) (x : Nat) (h : x<2*D.T) :
    Paths (none : Option (State D)) (maskR x) (maskB x) (.mask ⟨x,h⟩) := by
  induction x with
  | zero => exact .startBlue (.inr ⟨⟨0,h⟩,rfl,rfl⟩)
  | succ x ih =>
    have earlier : x<2*D.T := by omega
    by_cases e : maskRed x
    · obtain ⟨rr,bb⟩ := mask_rstep x e
      rw [rr,bb]
      exact .red (ih earlier) ⟨rfl,e⟩
    · obtain ⟨rr,bb⟩ := mask_bstep x e
      rw [rr,bb]
      exact .blue (ih earlier) ⟨rfl,e⟩

theorem mask_cell_exact (D : Spec m) (i j : Nat) (x : Fin (2*D.T)) :
    inputSet (graph D) (inputs D 0) i j (index D (.mask x))=true ↔ i=maskR x.val ∧ j=maskB x.val := by
  rw [main_exact]
  constructor
  · exact main_mask_info
  · rintro ⟨rfl,rfl⟩
    cases x with
    | mk v p => exact mask_paths D v p

theorem mask_on_diagonal (D : Spec m) (j : Nat) :
    (∃ x : Fin (2*D.T), inputSet (graph D) (inputs D 0) j j (index D (.mask x))=true) ↔ 0<j ∧ j≤D.T := by
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨a,b⟩ := (mask_cell_exact D j j x).mp u
    have h := mask_sum x.val
    have le := x.isLt
    omega
  · rintro ⟨pos,cap⟩
    let u : Fin (2*D.T) := ⟨2*j-1,by omega⟩
    refine ⟨u,(mask_cell_exact D j j u).mpr ?_⟩
    change j=maskR (2*j-1) ∧ j=maskB (2*j-1)
    have no : 2*j-1≠0 := by omega
    simp only [maskR,maskB,no,if_false]
    omega

theorem mask_blocks_actual_target (D : Spec m) (j : Nat) (pos : 0<j) (under : j≤D.T) :
    ¬IsPoint (inputSet (graph D) (inputs D 0) j j) (index D .target) := by
  intro h
  obtain ⟨x,yes⟩ := (mask_on_diagonal D j).mpr ⟨pos,under⟩
  rw [h (index D (.mask x)),single,decide_eq_true_eq] at yes
  have e := congrArg (decode D) yes
  simp at e

theorem late_target_iff_petals_clear (D : Spec m) (j : Nat) (Tpos : 0<D.T) (late : D.T<j) :
    IsPoint (inputSet (graph D) (inputs D 0) j j) (index D .target) ↔
      ∀ k (v : Fin (sizePetal D k)), inputSet (graph D) (inputs D 0) j j (index D (.petal k v))≠true := by
  constructor
  · intro h k v yes
    rw [h (index D (.petal k v)),single,decide_eq_true_eq] at yes
    have e := congrArg (decode D) yes
    simp at e
  · intro empty v
    apply Bool.eq_iff_iff.mpr
    simp only [single,decide_eq_true_eq]
    constructor
    · intro yes
      have p := (input_exact D 0 j j v).mp yes
      change Paths none j j (decode D v) at p
      have h := main_early p
      have eqr : index D (decode D v)=v := decode_inj D (decode_index D _)
      cases z : decode D v with
      | clock0 => simp [z,MainEarlyInfo] at h
      | clock1 => simp [z,MainEarlyInfo] at h
      | target => exact decode_inj D (z.trans (decode_index D _).symm)
      | feed x =>
        simp only [z,MainEarlyInfo] at h
        omega
      | mask x =>
        have e : index D (.mask x)=v := by simpa only [z] using eqr
        have pp := (mask_on_diagonal D j).mp ⟨x,e.symm ▸ yes⟩
        omega
      | petal k u =>
        have e : index D (.petal k u)=v := by simpa only [z] using eqr
        exact (empty k u (e.symm ▸ yes)).elim
    · rintro rfl
      exact (target_coordinates D j j).mpr ⟨rfl,by omega⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.mask_cell_exact
#print axioms ILR.G2W2SharedV22.mask_on_diagonal
#print axioms ILR.G2W2SharedV22.mask_blocks_actual_target
#print axioms ILR.G2W2SharedV22.late_target_iff_petals_clear
