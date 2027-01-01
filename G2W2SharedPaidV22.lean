import G2W2SharedMaskV22R2

/-! W2 §§2.2–2.3 exact paid entry into each actual petal. Each successful
petal route uses precisely one allowed red jump from the common feeder.
The remaining obligation is written as a true internal walk, so this
reduction does not assume residue regularity or a large-scale estimate. -/
namespace ILR.G2W2SharedV22

variable {m : Nat} {D : Spec m}

def PaidPetal (D : Spec m) (k : Fin m) (v : Fin (sizePetal D k)) (i j : Nat) : Prop :=
  ∃ (x : Fin D.A) (e : Fin (sizePetal D k)) (a b : Nat),
    Jump D k x e ∧ i=x.val+1+a ∧ j=1+b ∧ Walk (graphPetal D k) (single e) a b v

def PetalInfo (i j : Nat) : State D→Prop
  | .petal k v => PaidPetal D k v i j
  | _ => True

private theorem project_petal {i j : Nat} {v : State D} (h : Paths none i j v) : PetalInfo i j v := by
  induction h with
  | @startRed x e =>
    have eq : x=.clock0 := e
    subst x
    trivial
  | startBlue e =>
    rcases e with ⟨x,_,rfl⟩|⟨x,_,rfl⟩ <;> trivial
  | @red i j u v w e ih =>
    cases v <;> first | exact True.intro | skip
    rename_i k v
    cases u with
    | clock0 => exact e.elim
    | clock1 => exact e.elim
    | target => exact e.elim
    | mask s => exact e.elim
    | feed x =>
      have early : i=x.val ∧ j=1 := main_early w
      exact ⟨x,v,0,0,e,by omega,early.2,.start (by simp [single])⟩
    | petal l z =>
      obtain ⟨dst,same,h⟩ := e
      cases same
      obtain ⟨x,e,a,b,allowed,eqi,eqj,paid⟩ := ih
      exact ⟨x,e,a+1,b,allowed,by omega,eqj,.red paid h⟩
  | @blue i j u v _ e ih =>
    cases v <;> first | exact True.intro | skip
    rename_i k v
    cases u with
    | clock0 => exact e.elim
    | clock1 => exact e.elim
    | target => exact e.elim
    | mask s => exact e.elim
    | feed x => exact e.elim
    | petal l z =>
      obtain ⟨dst,same,h⟩ := e
      cases same
      obtain ⟨x,e,a,b,allowed,eqi,eqj,paid⟩ := ih
      exact ⟨x,e,a,b+1,allowed,eqi,by omega,.blue paid h⟩

private theorem attach_internal {c : Option (State D)} {k : Fin m} {u v : Fin (sizePetal D k)}
    {i j a b : Nat} (p : Paths c i j (.petal k u))
    (w : Walk (graphPetal D k) (single u) a b v) : Paths c (i+a) (j+b) (.petal k v) := by
  induction w with
  | @start v h =>
    have e : v=u := by simpa [single] using h
    subst v
    simpa only [Nat.add_zero] using p
  | @red a b s v w e ih =>
    rw [←Nat.add_assoc]
    exact .red ih ⟨v,rfl,e⟩
  | @blue a b s v w e ih =>
    rw [←Nat.add_assoc]
    exact .blue ih ⟨v,rfl,e⟩

theorem actual_petal_paid_exact (D : Spec m) (k : Fin m) (v : Fin (sizePetal D k)) (i j : Nat) :
    inputSet (graph D) (inputs D 0) i j (index D (.petal k v))=true ↔ PaidPetal D k v i j := by
  rw [main_exact]
  constructor
  · exact project_petal
  · rintro ⟨x,e,a,b,go,rfl,rfl,w⟩
    have source : Paths (none : Option (State D)) x.val 1 (.feed x) :=
      (main_exact D x.val 1 (.feed x)).mp ((feeder_coordinates D x.val 1 x).mpr ⟨rfl,rfl⟩)
    have enter : Paths (none : Option (State D)) (x.val+1) 1 (.petal k e) := .red source go
    exact attach_internal enter w

theorem late_target_paid_exact (D : Spec m) (j : Nat) (Tpos : 0<D.T) (late : D.T<j) :
    IsPoint (inputSet (graph D) (inputs D 0) j j) (index D .target) ↔
      ∀ k (v : Fin (sizePetal D k)), ¬PaidPetal D k v j j := by
  rw [late_target_iff_petals_clear D j Tpos late]
  constructor
  · intro d k v h
    exact d k v ((actual_petal_paid_exact D k v j j).mpr h)
  · intro d k v h
    exact d k v ((actual_petal_paid_exact D k v j j).mp h)

theorem actual_full_state_paid_cut (D : Spec m) (N : Nat) (hn : 2≤N) (Tpos : 0<D.T) :
    IsReachableIn (graph D) (inputs D) N ↔
      ∃ j, D.T<j ∧ j+j≤N ∧ ∀ k (v : Fin (sizePetal D k)), ¬PaidPetal D k v j j := by
  rw [actual_all_state_cut D N hn]
  constructor
  · rintro ⟨j,jpos,len,h⟩
    have late : D.T<j := by
      by_cases e : D.T<j
      · exact e
      · exact (mask_blocks_actual_target D j jpos (by omega) h).elim
    exact ⟨j,late,len,(late_target_paid_exact D j Tpos late).mp h⟩
  · rintro ⟨j,late,len,h⟩
    exact ⟨j,by omega,len,(late_target_paid_exact D j Tpos late).mpr h⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.actual_petal_paid_exact
#print axioms ILR.G2W2SharedV22.late_target_paid_exact
#print axioms ILR.G2W2SharedV22.actual_full_state_paid_cut
