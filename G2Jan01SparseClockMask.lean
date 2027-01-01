import G2Jan01SparseJoin

/-! The three-state physical clock and the finite alternating mask. Each
support claim refers to an actual path in the ILR graph with its real
input cost, including the early diagonal obstruction. -/
namespace ILR.G2Jan01.Sparse

def clockGraph : Graph 3 :=
  ⟨fun u v => decide (u.val=0 ∧ v.val=1),
   fun u v => decide ((u.val=1 ∧ v.val=0) ∨ (u.val=0 ∧ v.val=2))⟩

def clockInput : InputSupport 3 :=
  ⟨fun v => decide (v.val=0),fun _ => false⟩

def clockPattern (v : Fin 3) (i j : Nat) : Prop :=
  (v.val=0 ∧ i=j+1) ∨ (v.val=1 ∧ i=j+2) ∨
    (v.val=2 ∧ i=j ∧ 1≤j)

private theorem clock_walk_forward {v : Fin 3} {i j : Nat}
    (h : Walk clockGraph clockInput.red i j v) :
    (v.val=0 ∧ i=j) ∨ (v.val=1 ∧ i=j+1) ∨ (v.val=2 ∧ j=i+1) := by
  induction h with
  | start hs => simp [clockInput] at hs; exact Or.inl ⟨hs,rfl⟩
  | red hw he ih => simp [clockGraph] at he; omega
  | blue hw he ih => simp [clockGraph] at he; omega

private theorem clock_base (j : Nat) : Walk clockGraph clockInput.red j j (0 : Fin 3) := by
  induction j with
  | zero => exact Walk.start (by decide)
  | succ j ih =>
    exact Walk.blue (Walk.red (v:=(1:Fin 3)) ih (by decide)) (by decide)

theorem clock_input_exact (i j : Nat) (v : Fin 3) :
    inputSet clockGraph clockInput i j v=true ↔ clockPattern v i j := by
  rw [inputSet_iff_walk]
  constructor
  · intro hw
    cases hw with
    | red h => have e := clock_walk_forward h; unfold clockPattern; omega
    | blue h => exact False.elim (walk_no_seed clockGraph clockInput.blue (fun _ => rfl) h)
  · intro h
    rcases h with ⟨hv,eq⟩ | ⟨hv,eq⟩ | ⟨hv,eq,jp⟩
    · have ve : v=(0:Fin 3) := Fin.ext hv
      subst v
      rw [eq]
      exact InputWalk.red (clock_base j)
    · have ve : v=(1:Fin 3) := Fin.ext hv
      subst v
      rw [eq,show j+2=(j+1)+1 by omega]
      exact InputWalk.red (Walk.red (clock_base j) (by decide))
    · have ve : v=(2:Fin 3) := Fin.ext hv
      subst v
      obtain ⟨k,keq⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      subst i
      rw [keq,Nat.succ_eq_add_one]
      exact InputWalk.red (Walk.blue (clock_base k) (by decide))

def maskRedAt (t : Nat) : Prop := t=0 ∨ t%2=1

def maskGraph (T : Nat) : Graph (2*T) :=
  ⟨fun u v => decide (v.val=u.val+1 ∧ (u.val=0 ∨ u.val%2=1)),
   fun u v => decide (v.val=u.val+1 ∧ ¬(u.val=0 ∨ u.val%2=1))⟩

def maskInput (T : Nat) : InputSupport (2*T) :=
  ⟨fun _ => false, fun v => decide (v.val=0)⟩

private theorem mask_walk_length {T i j : Nat} {v : Fin (2*T)}
    (h : Walk (maskGraph T) (maskInput T).blue i j v) : v.val=i+j := by
  induction h with
  | start he => simpa [maskInput] using he
  | red hw he ih => simp [maskGraph] at he; omega
  | blue hw he ih => simp [maskGraph] at he; omega

theorem mask_hit_length {T i j : Nat} {v : Fin (2*T)}
    (h : inputSet (maskGraph T) (maskInput T) i j v=true) :
    i+j=v.val+1 := by
  obtain hw := (inputSet_iff_walk _ _ _ _ _).mp h
  cases hw with
  | red hr => exact False.elim (walk_no_seed _ _ (fun _ => rfl) hr)
  | blue hb => have e := mask_walk_length hb; omega

theorem mask_late_empty (T i j : Nat) (late : 2*T<i+j) :
    ∀ v, inputSet (maskGraph T) (maskInput T) i j v=false := by
  intro v
  cases e : inputSet (maskGraph T) (maskInput T) i j v
  · rfl
  · have hp := mask_hit_length e
    have hv := v.isLt
    omega

/-- Exact endpoint on the mask, after j red and j blue inclusive of
the initial blue injection. It is a real walk through the alternating word. -/
private theorem mask_diag_walk (T : Nat) :
    ∀ k : Nat, k+1≤T → ∃ (x : Fin (2*T)), x.val=2*k+1 ∧
      Walk (maskGraph T) (maskInput T).blue (k+1) k x := by
  intro k
  induction k with
  | zero =>
    intro h
    let v : Fin (2*T) := ⟨0,by omega⟩
    let w : Fin (2*T) := ⟨1,by omega⟩
    have st : Walk (maskGraph T) (maskInput T).blue 0 0 v := Walk.start (by simp [maskInput,v])
    have e : (maskGraph T).red v w=true := by simp [maskGraph,v,w]
    exact ⟨w,rfl,Walk.red st e⟩
  | succ k ih =>
    intro h
    obtain ⟨v,hv,p⟩ := ih (by omega)
    let x : Fin (2*T) := ⟨2*k+2,by omega⟩
    let y : Fin (2*T) := ⟨2*k+3,by omega⟩
    have xx : x.val=2*k+2 := rfl
    have yy : y.val=2*k+3 := rfl
    have e1 : (maskGraph T).red v x=true := by
      simp only [maskGraph,decide_eq_true_eq]
      exact ⟨by omega,Or.inr (by omega)⟩
    have e2 : (maskGraph T).blue x y=true := by
      simp only [maskGraph,decide_eq_true_eq]
      exact ⟨by omega,by omega⟩
    exact ⟨y,by omega,Walk.blue (Walk.red p e1) e2⟩

theorem mask_early_hit (T j : Nat) (lo : 0<j) (hi : j≤T) :
    ∃ v, inputSet (maskGraph T) (maskInput T) j j v=true := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  obtain ⟨v,_,p⟩ := mask_diag_walk T k (by omega)
  exact ⟨v,(inputSet_iff_walk _ _ _ _ _).mpr (by rw [h,Nat.succ_eq_add_one]; exact InputWalk.blue p)⟩

def finiteClock : Component := ⟨3,clockGraph,clockInput⟩

def finiteMask (T : Nat) : Component := ⟨2*T,maskGraph T,maskInput T⟩

end ILR.G2Jan01.Sparse
#print axioms ILR.G2Jan01.Sparse.clock_input_exact
#print axioms ILR.G2Jan01.Sparse.mask_hit_length
#print axioms ILR.G2Jan01.Sparse.mask_late_empty
#print axioms ILR.G2Jan01.Sparse.mask_early_hit
