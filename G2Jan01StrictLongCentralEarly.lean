import G2Jan01StrictLongCentralGlobal

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m : Nat} {G : Graph (cost d X+m)}

abbrev axis (j : Nat) (h : 1≤j ∧ j≤d+2) (fit : d+2≤X) : Fin (cost d X) :=
  ⟨4*d+3+j,by unfold cost;omega⟩
abbrev vertical (j : Nat) (h : 1≤j ∧ j≤d+1) (fit : d+2≤X) : Fin (cost d X) :=
  ⟨5*d+5+j,by unfold cost;omega⟩
abbrev horizontal (j : Nat) (h : d+2≤j ∧ j≤X) : Fin (cost d X) :=
  ⟨5*d+4+j,by unfold cost;omega⟩
abbrev aux : Fin (cost d X) := ⟨4*d+3,by unfold cost;omega⟩

theorem axis_walk (fit : d+2≤X) (j : Nat) (h : 1≤j ∧ j≤d+2) :
    Walk (graph d X) (single root) j 0 (axis j h fit) := by
  induction j with
  | zero=>omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      have start : Walk (graph d X) (single root) 0 0 root := .start (by simp [single])
      refine .red start ((actual_red _ _).mpr ?_)
      right;right;right;left
      exact ⟨rfl,by change 4*d+3+1=4*d+4;omega⟩
    · have p := ih (by omega)
      refine .red p ((actual_red _ _).mpr ?_)
      right;right;right;right;left
      change 4*d+4≤4*d+3+j ∧ 4*d+3+j<5*d+5 ∧ 4*d+3+(j+1)=4*d+3+j+1
      omega

theorem aux_hit (fit : d+2≤X) : Walk (graph d X) (single root) 1 1 aux := by
  refine .blue (axis_walk fit 1 (by omega)) ((actual_blue _ _).mpr ?_)
  right;right;right;right;right;left
  exact ⟨by change 4*d+3+1=4*d+4;omega,rfl⟩

theorem mask_alt_hit (fit : d+2≤X) : Walk (graph d X) (single root) 1 2 mask := by
  refine .blue (aux_hit fit) ((actual_blue _ _).mpr ?_)
  right;right;right;right;right;right;left
  exact ⟨rfl,rfl⟩

theorem vertical_walk (fit : d+2≤X) (j : Nat) (h : 1≤j ∧ j≤d+1) :
    Walk (graph d X) (single root) (d+2) j (vertical j h fit) := by
  induction j with
  | zero=>omega
  | succ j ih =>
    by_cases z : j=0
    · subst j
      refine .blue (axis_walk fit (d+2) (by omega)) ((actual_blue _ _).mpr ?_)
      right;right;right;right;right;right;right
      change 5*d+5≤4*d+3+(d+2) ∧ 4*d+3+(d+2)<6*d+6 ∧ 5*d+5+1=4*d+3+(d+2)+1
      omega
    · refine .blue (ih (by omega)) ((actual_blue _ _).mpr ?_)
      right;right;right;right;right;right;right
      change 5*d+5≤5*d+5+j ∧ 5*d+5+j<6*d+6 ∧ 5*d+5+(j+1)=5*d+5+j+1
      omega

theorem horizontal_walk (fit : d+2≤X) (k : Nat) (h : d+2+k≤X) :
    Walk (graph d X) (single root) (d+2+k) (d+1) (horizontal (d+2+k) (by omega)) := by
  induction k with
  | zero =>
    have p := vertical_walk fit (d+1) (by omega)
    convert p using 1
    apply Fin.ext
    change 5*d+4+(d+2+0)=5*d+5+(d+1)
    omega
  | succ k ih =>
    refine .red (ih (by omega)) ((actual_red _ _).mpr ?_)
    right;right;right;right;right
    change 6*d+6≤5*d+4+(d+2+k) ∧ 5*d+4+(d+2+(k+1))=5*d+4+(d+2+k)+1 ∧
      5*d+4+(d+2+(k+1))<cost d X
    unfold cost
    omega

/-- Exact chosen early witness for each central non-target state. The
terminal masker uses only its alternative low-blue 2,2 input coordinate. -/
def Early (d X v x y : Nat) : Prop :=
  (v=0 ∧ x=0 ∧ y=0) ∨
  (1≤v ∧ v≤d ∧ x=0 ∧ y=v) ∨
  (∃ j, j<2*d ∧ v=d+1+j ∧ x=1+min j d ∧ y=d+(j-d)) ∨
  (3*d+2≤v ∧ v<4*d+2 ∧ x=v-(3*d+2) ∧ y=d+1) ∨
  (v=4*d+2 ∧ x=1 ∧ y=2) ∨
  (v=4*d+3 ∧ x=1 ∧ y=1) ∨
  (4*d+4≤v ∧ v≤5*d+5 ∧ x=v-(4*d+3) ∧ y=0) ∨
  (5*d+6≤v ∧ v≤6*d+6 ∧ x=d+2 ∧ y=v-(5*d+5)) ∨
  (6*d+7≤v ∧ v<cost d X ∧ x=v-(5*d+4) ∧ y=d+1)

theorem early_quiet (hd : 3≤d) (e : Early d X v x y) :
    x<d+2 ∨ y<d+2 := by
  unfold Early at e
  rcases e with e|e|⟨j,h,u,p,q⟩|e|e|e|e|e|e
  all_goals omega

theorem early_unique (hd : 3≤d) (e : Early d X v x y) (q : Info d X u x y) :
    u=v := by
  unfold Early at e
  unfold Info at q
  rcases e with e|e|⟨i,it,iv,ix,iy⟩|e|e|e|e|e|e
  all_goals rcases q with q|q|⟨t,j,jt,ju,jx,jy⟩|⟨u,t,tx,ty⟩|q|q|q|q|q|q
  all_goals try omega
  all_goals
    by_cases z : t=0
    · simp [z] at *
      omega
    · have p := Nat.mul_le_mul_left d (show 1≤t by omega)
      rw [Nat.mul_one] at p
      omega

theorem early_walk (hd : 3≤d) (fit : d+2≤X) (v : Fin (cost d X))
    (e : Early d X v.val x y) : Walk (graph d X) (single root) x y v := by
  unfold Early at e
  rcases e with ⟨e,rfl,rfl⟩|⟨lo,hi,rfl,rfl⟩|⟨j,jt,eq,rfl,rfl⟩|⟨lo,hi,rfl,rfl⟩|
    ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨lo,hi,rfl,rfl⟩|⟨lo,hi,rfl,rfl⟩|⟨lo,hi,rfl,rfl⟩
  · have eq : v=root := Fin.ext e
    rw [eq]
    exact .start (by simp [single])
  · have p := lead_walk (X:=X) v.val hi
    rwa [show pre (X:=X) v.val hi=v from Fin.ext rfl] at p
  · have p := clock_partial hd (enter_clock (X:=X) hd) j jt
    rwa [show onClock (X:=X) j jt=v from Fin.ext eq.symm] at p
  · have h : v.val-(3*d+2)≤d := by omega
    have p := mask_walk (X:=X) (v.val-(3*d+2)) h
    rwa [show onMask (X:=X) (v.val-(3*d+2)) h=v from Fin.ext (by change 3*d+2+(v.val-(3*d+2))=v.val;omega)] at p
  · have eq : v=mask := Fin.ext e
    rw [eq]
    exact mask_alt_hit fit
  · have eq : v=aux := Fin.ext e
    rw [eq]
    exact aux_hit fit
  · have h : 1≤v.val-(4*d+3)∧v.val-(4*d+3)≤d+2 := by omega
    have p := axis_walk fit (v.val-(4*d+3)) h
    rwa [show axis (X:=X) (v.val-(4*d+3)) h fit=v from Fin.ext (by change 4*d+3+(v.val-(4*d+3))=v.val;omega)] at p
  · have h : 1≤v.val-(5*d+5)∧v.val-(5*d+5)≤d+1 := by omega
    have p := vertical_walk fit (v.val-(5*d+5)) h
    rwa [show vertical (v.val-(5*d+5)) h fit=v from Fin.ext (by change 5*d+5+(v.val-(5*d+5))=v.val;omega)] at p
  · have h : d+2+(v.val-(6*d+6))≤X := by unfold cost at hi;omega
    have p := horizontal_walk fit (v.val-(6*d+6)) h
    rw [show horizontal (d+2+(v.val-(6*d+6))) (by omega)=v from Fin.ext (by change 5*d+4+(d+2+(v.val-(6*d+6)))=v.val;omega)] at p
    convert p using 1
    omega

theorem every_early (hd : 3≤d) (fit : d+2≤X) (v : Fin (cost d X)) (ne : v≠target) :
    ∃ x y, Early d X v.val x y := by
  have nt : v.val≠3*d+1 := fun e=>ne (Fin.ext e)
  have vl := v.isLt
  unfold Early
  by_cases a : v.val=0
  · exact ⟨0,0,Or.inl ⟨a,rfl,rfl⟩⟩
  by_cases b : v.val≤d
  · exact ⟨0,v.val,Or.inr (Or.inl ⟨by omega,b,rfl,rfl⟩)⟩
  by_cases c : v.val≤3*d
  · let j := v.val-(d+1)
    refine ⟨1+min j d,d+(j-d),Or.inr (Or.inr (Or.inl ⟨j,?_,?_,rfl,rfl⟩))⟩ <;> dsimp [j] <;> omega
  by_cases a : v.val<4*d+2
  · exact ⟨v.val-(3*d+2),d+1,by right;right;right;left;omega⟩
  by_cases b : v.val=4*d+2
  · exact ⟨1,2,by right;right;right;right;left;omega⟩
  by_cases c : v.val=4*d+3
  · exact ⟨1,1,by right;right;right;right;right;left;omega⟩
  by_cases a : v.val≤5*d+5
  · exact ⟨v.val-(4*d+3),0,by right;right;right;right;right;right;left;omega⟩
  by_cases b : v.val≤6*d+6
  · exact ⟨d+2,v.val-(5*d+5),by right;right;right;right;right;right;right;left;omega⟩
  exact ⟨v.val-(5*d+4),d+1,by right;right;right;right;right;right;right;right;omega⟩

/-- All actual branch edges depart from the shared red address spine:
the attached branch leaves only by a real blue arc. -/
def AddressOnly (G : Graph (cost d X+m)) : Prop :=
  ∀ (c : Bool) (u : Fin (cost d X)) (v : Fin m),edge G c (u.castAdd m) (v.natAdd (cost d X))=true →
    6*d+6≤u.val ∧ c=false

theorem branch_not_early (hd : 3≤d) (C : CentralExtension G) (A : AddressOnly G)
    {x y : Nat} {v : Fin (cost d X+m)} (p : Walk G (single rootFull) x y v) :
    ∀ w : Fin m,v=w.natAdd (cost d X)→d+2≤x ∧ d+2≤y := by
  induction p with
  | @start w h =>
    intro v e
    have eq : w=rootFull := by simpa [single] using h
    exact False.elim (left_right_ne root v (eq.symm.trans e))
  | @red x y u v p e ih =>
    intro w eq
    subst v
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · have wrong := (A true u w e).2
      contradiction
    · have h := ih u rfl
      omega
  | @blue x y u v p e ih =>
    intro w eq
    subst v
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · have h := A false u w e
      have l := left_walk_restrict C p u rfl
      have q := walk_sound hd l
      unfold Info at q
      rcases q with q|q|⟨t,j,jt,e1,e2,e3⟩|⟨q,t,tx,ty⟩|q|q|q|q|q|q
      all_goals omega
    · have h := ih u rfl
      omega

/-- Every non-target central state is isolated in the ORIGINAL full
graph independently of external cyclic activity. -/
theorem central_early_survives (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (v : Fin (cost d X)) (ne : v≠target) :
    ∃ x y, IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) (v.castAdd m) := by
  obtain ⟨x,y,e⟩ := every_early hd fit v ne
  have l := early_walk hd fit v e
  refine ⟨x,y,?_⟩
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [full_input]
  simp only [single,decide_eq_true_eq]
  constructor
  · intro p
    rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
    · have q := walk_sound hd (left_walk_restrict C p w rfl)
      have eq : w=v := Fin.ext (early_unique hd e q)
      rw [eq]
    · have bad := branch_not_early hd C A p w rfl
      have quiet := early_quiet hd e
      omega
  · intro eq
    subst w
    exact left_walk_lift C l

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.early_unique
#print axioms ILR.G2Jan01.Strict.LongCentral.every_early
#print axioms ILR.G2Jan01.Strict.LongCentral.branch_not_early
#print axioms ILR.G2Jan01.Strict.LongCentral.central_early_survives

