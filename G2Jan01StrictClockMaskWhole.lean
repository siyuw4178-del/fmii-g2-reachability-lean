import G2Jan01StrictClockMaskJoin

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {base T pad m : Nat} {H : Graph m} {b : Fin m}

/-- Literal distribution branch interface: its root is the first physical
blue vertex after the single input root. Coordinates count only right-side
edges, before the uniquely determined one-blue bridge shift. -/
def BranchShortPrefix (H : Graph m) (b : Fin m) : Prop :=
  ∀ v x y,Walk H (single b) x y v→y+1≤3→x=0

def BranchEarlyWitnesses (H : Graph m) (b : Fin m) (P : Nat) : Prop :=
  ∀ v : Fin m,∃ x y : Nat,
    (x=0 ∨ x+3<y+1) ∧ x+y+2≤6+2*P ∧
    Walk H (single b) x y v ∧
    ∀ w,Walk H (single b) x y w→w=v

def BranchTargetResidues (H : Graph m) (b : Fin m) (T P : Nat) : Prop :=
  ∀ t,T<t→((∀ v,¬Walk H (single b) (2+t) (2+t) v) ↔ P∣t)

theorem whole_point (x y : Nat) {v : Fin (cost base T pad+m)}
    (hit : Walk (wholeGraph base T pad H b) (single wholeRoot) x y v)
    (unique : ∀ w,Walk (wholeGraph base T pad H b) (single wholeRoot) x y w→w=v) :
    IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) (x+1) y) v := by
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [whole_input_iff]
  simp only [single,decide_eq_true_eq]
  exact ⟨unique w,fun e=>e ▸ hit⟩

theorem left_early_survives (hb : 4≤base) (pref : BranchShortPrefix H b)
    (v : Fin (cost base T pad)) (ne : v≠target) :
    ∃ x y : Nat,x+y+1≤cost base T pad ∧
      IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) (x+1) y) (v.castAdd m) := by
  obtain ⟨x,y,short,quiet,budget,iso⟩ := bounded_nontarget_witness hb v ne
  have hit := (input_exact hb x y v).mp iso.hit
  refine ⟨x,y,budget,whole_point x y ((whole_left_walk_iff hb _ _ _).mpr hit) ?_⟩
  intro w h
  rcases fin_join_cases w with ⟨u,rfl⟩|⟨u,rfl⟩
  · have h' := (whole_left_walk_iff hb _ _ _).mp h
    have actual := (input_exact hb x y u).mpr h'
    rw [iso u] at actual
    have e : u=v := by simpa [single] using actual
    rw [e]
  · obtain ⟨j,e,p⟩ := (whole_right_walk_iff hb _ _ _).mp h
    have hx := pref u x j p (by omega)
    have hy := quiet hx
    omega

theorem right_early_survives (hb : 4≤base) (early : BranchEarlyWitnesses H b P) (v : Fin m) :
    ∃ x y : Nat,x+y+1≤6+2*P ∧
      IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) (x+1) y)
        (v.natAdd (cost base T pad)) := by
  obtain ⟨x,y,quiet,bud,hit,only⟩ := early v
  refine ⟨x,y+1,by omega,whole_point x (y+1) ((whole_right_walk_iff hb _ _ _).mpr ⟨y,rfl,hit⟩) ?_⟩
  intro w h
  rcases fin_join_cases w with ⟨u,rfl⟩|⟨u,rfl⟩
  · have p := (whole_left_walk_iff hb _ _ _).mp h
    exact False.elim (quiet_not_central hb (by omega) quiet p)
  · obtain ⟨j,e,p⟩ := (whole_right_walk_iff hb _ _ _).mp h
    have eq : j=y := by omega
    subst j
    rw [only u p]

/-- Exact full original input support at the actual target is the
left-block early masker plus the actual right-block walk competitors. -/
theorem whole_target_isolation (hb : 4≤base) (t : Nat) :
    IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) (2+t+1) (3+t))
      (target.castAdd m) ↔ T<t∧∀ v,¬Walk H (single b) (2+t) (2+t) v := by
  constructor
  · intro iso
    refine ⟨?_,?_⟩
    · by_contra! h
      let v : Fin (cost base T pad) := maskNode (2*t+3) (by omega)
      have hv : Info base T pad v.val (2+t) (3+t) :=
        (target_line_exact hb v t).mpr (Or.inr ⟨h,rfl⟩)
      have hw : Walk (wholeGraph base T pad H b) (single wholeRoot) (2+t) (3+t) (v.castAdd m) :=
        (whole_left_walk_iff hb _ _ _).mpr hv
      have hit := (whole_input_iff _ _ _).mpr hw
      rw [iso (v.castAdd m)] at hit
      have e : v.castAdd m=target.castAdd m := by simpa [single] using hit
      have ev : maskStart base T pad+2*t+3=5 := congrArg Fin.val e
      unfold maskStart at ev
      omega
    · intro v h
      have hw : Walk (wholeGraph base T pad H b) (single wholeRoot) (2+t) (3+t) (v.natAdd (cost base T pad)) :=
        (whole_right_walk_iff hb _ _ _).mpr ⟨2+t,by omega,h⟩
      have hit := (whole_input_iff _ _ _).mpr hw
      rw [iso (v.natAdd (cost base T pad))] at hit
      have e : v.natAdd (cost base T pad)=target.castAdd m := by simpa [single] using hit
      exact right_left_ne target v e
  · rintro ⟨late,clear⟩
    have ht := (target_line_exact hb (target : Fin (cost base T pad)) t).mpr (Or.inl rfl)
    apply whole_point (2+t) (3+t) ((whole_left_walk_iff hb _ _ _).mpr ht)
    intro w h
    rcases fin_join_cases w with ⟨v,rfl⟩|⟨v,rfl⟩
    · have ht := (whole_left_walk_iff hb _ _ _).mp h
      rcases (target_line_exact hb v t).mp ht with eq|⟨le,_⟩
      · have e : v=target := Fin.ext eq
        rw [e]
      · omega
    · obtain ⟨j,e,p⟩ := (whole_right_walk_iff hb _ _ _).mp h
      have hj : j=2+t := by omega
      rw [hj] at p
      exact False.elim (clear v p)

theorem min_target (hb : 4≤base) (diag : BranchTargetResidues H b T P) (pos : T<P)
    (i j : Nat)
    (iso : IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) i j)
      (target.castAdd m)) : 6 + 2 * P ≤ i + j := by
  cases i with
  | zero =>
    have h := whole_zero_red (base:=base) (T:=T) (pad:=pad) (H:=H) (b:=b) j (target.castAdd m)
    have hit := iso.hit
    rw [h] at hit
    contradiction
  | succ x =>
    have path := (whole_input_iff x j _).mp iso.hit
    have p := (whole_left_walk_iff hb x j target).mp path
    have q : 2≤x∧j=x+1 := by simpa [Info] using p
    let t := x-2
    have e1 : x+1=2+t+1 := by dsimp [t];omega
    have e2 : j=3+t := by dsimp [t];omega
    rw [e1,e2] at iso
    obtain ⟨late,clear⟩ := (whole_target_isolation hb t).mp iso
    have div := (diag t late).mp clear
    have bound := Nat.le_of_dvd (show 0<t by omega) div
    omega

/-- Exact finite LRI at the *whole original graph*, once the genuinely
isolating right distribution branch with its target residues is supplied.
The field BranchTargetResidues is the still separate local modular proof,
not an assumed full global reachability theorem. -/
theorem exact_whole_threshold (hb : 4≤base)
    (pref : BranchShortPrefix H b) (early : BranchEarlyWitnesses H b P)
    (diag : BranchTargetResidues H b T P) (pos : T<P)
    (budget : cost base T pad≤6+2*P) (N : Nat) :
    IsReachableIn (wholeGraph base T pad H b) (wholeInputs base T pad m) N ↔ 6+2*P≤N := by
  constructor
  · intro h
    obtain ⟨i,x,y,_,lim,iso⟩ := h.2 (target.castAdd m)
    have e : i=0 := Fin.ext (by have := i.isLt;omega)
    subst i
    exact (min_target hb diag pos x.val y.val iso).trans lim
  · intro bound
    refine ⟨by omega,?_⟩
    intro v
    have pt : ∃ i j : Nat, 0 < i + j ∧ i + j ≤ 6 + 2 * P ∧
        IsPoint (inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) i j) v := by
      rcases fin_join_cases v with ⟨u,rfl⟩|⟨u,rfl⟩
      · by_cases eq : u=target
        · subst u
          exact ⟨2+P+1,3+P,by omega,by omega,
            (whole_target_isolation hb P).mpr ⟨pos,(diag P pos).mpr (Nat.dvd_refl P)⟩⟩
        · obtain ⟨x,y,cap,iso⟩ := left_early_survives hb pref u eq
          exact ⟨x+1,y,by omega,by omega,iso⟩
      · obtain ⟨x,y,cap,iso⟩ := right_early_survives hb early u
        exact ⟨x+1,y,by omega,by omega,iso⟩
    obtain ⟨i,j,positive,le,iso⟩ := pt
    exact ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,positive,by change i+j≤N;omega,iso⟩

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.left_early_survives
#print axioms ILR.G2Jan01.Strict.ClockMask.right_early_survives
#print axioms ILR.G2Jan01.Strict.ClockMask.whole_target_isolation
#print axioms ILR.G2Jan01.Strict.ClockMask.exact_whole_threshold

