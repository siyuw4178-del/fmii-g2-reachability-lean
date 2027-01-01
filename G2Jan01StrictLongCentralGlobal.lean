import G2Jan01StrictLongCentralPaths

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m : Nat} {G : Graph (cost d X+m)}

abbrev rootFull : Fin (cost d X+m) := root.castAdd m
abbrev targetFull : Fin (cost d X+m) := target.castAdd m
noncomputable def inputsFull (d X m : Nat) : Inputs (cost d X+m) 1 :=
  fun _=>⟨single rootFull,empty⟩

/-- Exact retained central block inside the original full state graph.
Its literal physical vertices and arcs are not contracted.  There can be
arbitrarily many distinct branch attachments, but no return edge. -/
structure CentralExtension (G : Graph (cost d X+m)) : Prop where
  left : ∀ (c : Bool) (u v : Fin (cost d X)), edge G c (u.castAdd m) (v.castAdd m)=edge (graph d X) c u v
  noReturn : ∀ (c : Bool) (u : Fin m) (v : Fin (cost d X)),edge G c (u.natAdd (cost d X)) (v.castAdd m)=false

theorem left_walk_lift (C : CentralExtension G) {x y : Nat} {v : Fin (cost d X)}
    (p : Walk (graph d X) (single root) x y v) :
    Walk G (single rootFull) x y (v.castAdd m) := by
  induction p with
  | @start w h =>
    have e : w=root := by simpa [single] using h
    subst w
    exact .start (by simp [single,rootFull])
  | @red x y u v p e ih =>
    apply Walk.red ih
    exact (C.left true u v).trans e
  | @blue x y u v p e ih =>
    apply Walk.blue ih
    exact (C.left false u v).trans e

theorem left_walk_restrict (C : CentralExtension G) {x y : Nat} {v : Fin (cost d X+m)}
    (p : Walk G (single rootFull) x y v) : ∀ w : Fin (cost d X),v=w.castAdd m →
    Walk (graph d X) (single root) x y w := by
  induction p with
  | @start u h =>
    intro v eq
    have e : u=rootFull := by simpa [single] using h
    have f : v=root := by
      apply Fin.ext
      have t := congrArg (fun z : Fin (cost d X+m)=>z.val) (eq.symm.trans e)
      exact t
    subst v
    exact .start (by simp [single])
  | @red x y u v p e ih =>
    intro w eq
    subst v
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · apply Walk.red (ih u rfl)
      exact (C.left true u w).symm.trans e
    · have no := C.noReturn true u w
      rw [show edge G true (u.natAdd (cost d X)) (w.castAdd m)=true from e] at no
      contradiction
  | @blue x y u v p e ih =>
    intro w eq
    subst v
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · apply Walk.blue (ih u rfl)
      exact (C.left false u w).symm.trans e
    · have no := C.noReturn false u w
      rw [show edge G false (u.natAdd (cost d X)) (w.castAdd m)=true from e] at no
      contradiction

theorem full_input (x y : Nat) (v : Fin (cost d X+m)) :
    inputSet G (inputsFull d X m 0) (x+1) y v=true ↔ Walk G (single rootFull) x y v := by
  rw [inputSet_iff_walk]
  constructor
  · intro p
    cases p with
    | red h=>exact h
    | blue h=>exact False.elim (ClockMask.walk_empty h)
  · intro h
    exact .red h

theorem zero_red_input (y : Nat) (v : Fin (cost d X+m)) :
    inputSet G (inputsFull d X m 0) 0 y v=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  rw [inputSet_iff_walk] at p
  cases p with
  | blue h=>exact ClockMask.walk_empty h

/-- The branch competition condition is precisely the full original
physical support at the prescribed diagonal ray, not a scalar proxy. -/
def BranchClear (G : Graph (cost d X+m)) (t : Nat) : Prop :=
  ∀ v : Fin m, ¬Walk G (single rootFull) (d+d*t) (d+1+d*t) (v.natAdd (cost d X))

def BranchResidues (G : Graph (cost d X+m)) (P : Nat) : Prop :=
  ∀ t,0<t→(BranchClear G t ↔ P∣t)

/-- For all t, isolation on the exact long-clock ray is equivalent to
t>0 and absence of actual external branch competitors. -/
theorem target_isolated (hd : 3≤d) (C : CentralExtension G) (t : Nat) :
    IsPoint (inputSet G (inputsFull d X m 0) (d+d*t+1) (d+1+d*t)) targetFull ↔
      0<t ∧ BranchClear G t := by
  constructor
  · intro iso
    refine ⟨?_,?_⟩
    · by_cases eq : t=0
      · subst t
        have p := left_walk_lift C (first_mask_hit (d:=d) (X:=X))
        have actual := (full_input (G:=G) d (d+1) (mask.castAdd m)).mpr p
        have a := iso (mask.castAdd m)
        simp only [Nat.mul_zero,Nat.add_zero] at a
        rw [a] at actual
        have e : (mask (d:=d) (X:=X)).castAdd m=targetFull (d:=d) (X:=X) (m:=m) := by simpa [single] using actual
        have ev : 4*d+2=3*d+1 := congrArg Fin.val e
        omega
      · omega
    · intro v h
      have actual := (full_input _ _ _).mpr h
      rw [iso (v.natAdd (cost d X))] at actual
      have e : v.natAdd (cost d X)=targetFull := by simpa [single] using actual
      exact right_left_ne target v e
  · rintro ⟨pos,clear⟩
    intro v
    apply Bool.eq_iff_iff.mpr
    rw [full_input]
    simp only [single,decide_eq_true_eq]
    constructor
    · intro h
      rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
      · have w := left_walk_restrict C h v rfl
        rcases central_diagonal_clear hd t v w with e|⟨z,_⟩
        · rw [e]
        · omega
      · exact False.elim (clear v h)
    · intro e
      subst v
      exact left_walk_lift C (target_hit hd t)

theorem target_minimum (hd : 3≤d) (C : CentralExtension G) (P : Nat)
    (res : BranchResidues G P) (i j : Nat)
    (iso : IsPoint (inputSet G (inputsFull d X m 0) i j) targetFull) :
    2 * (d + 1 + d * P) ≤ i + j := by
  cases i with
  | zero =>
    have h := iso.hit
    rw [zero_red_input] at h
    contradiction
  | succ x =>
    have w := (full_input x j _).mp iso.hit
    have w' := left_walk_restrict C w target rfl
    obtain ⟨t,e,f⟩ := target_ray hd x j w'
    rw [e,f] at iso ⊢
    obtain ⟨pos,clear⟩ := (target_isolated hd C t).mp iso
    have dvd := (res t pos).mp clear
    have le := Nat.le_of_dvd pos dvd
    have le' := Nat.mul_le_mul_left d le
    omega

theorem target_first (hd : 3≤d) (C : CentralExtension G) {P : Nat}
    (res : BranchResidues G P) (pos : 0<P) :
    IsPoint (inputSet G (inputsFull d X m 0) (d+d*P+1) (d+1+d*P)) targetFull ∧
      (∀ i j, IsPoint (inputSet G (inputsFull d X m 0) i j) targetFull → 2 * (d + 1 + d * P) ≤ i + j) := by
  refine ⟨(target_isolated hd C P).mpr ⟨pos,(res P pos).mpr (Nat.dvd_refl P)⟩,?_⟩
  exact target_minimum hd C P res

/-- The correct paper claim is a lower bound on the entire LRI, not
that all other physical vertices have appeared before the target. -/
theorem original_reachability_lower (hd : 3≤d) (C : CentralExtension G) (P : Nat)
    (res : BranchResidues G P) (N : Nat) :
    IsReachableIn G (inputsFull d X m) N → 2 * (d + 1 + d * P) ≤ N := by
  intro h
  obtain ⟨i,x,y,_,lim,iso⟩ := h.2 targetFull
  have e : i=0 := Fin.ext (by have := i.isLt;omega)
  subst i
  exact (target_minimum hd C P res x.val y.val iso).trans lim

/-- Padding is paid exactly on the real red address spine, by increasing X. -/
theorem same_budget_pad {n : Nat} (fit : cost d X+m≤n) :
    ∃ pad : Nat,cost d (X+pad)+m=n := by
  refine ⟨n-(cost d X+m),?_⟩
  unfold cost at *
  omega

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.left_walk_lift
#print axioms ILR.G2Jan01.Strict.LongCentral.left_walk_restrict
#print axioms ILR.G2Jan01.Strict.LongCentral.target_isolated
#print axioms ILR.G2Jan01.Strict.LongCentral.target_first
#print axioms ILR.G2Jan01.Strict.LongCentral.original_reachability_lower
#print axioms ILR.G2Jan01.Strict.LongCentral.same_budget_pad

