import G2Jan01SparseThetaLate

/-! Exact disjoint union of finite FM-II state graphs and input columns.
Both directions are proved on the original ILR Walk/InputWalk; support
union does not equate unrelated root paths or invent transitions. -/
namespace ILR.G2Jan01.Sparse

def joinEdge (R : Fin n → Fin n → Bool) (S : Fin m → Fin m → Bool) :
    Fin (n+m) → Fin (n+m) → Bool :=
  fun u v => Fin.addCases (fun i => Fin.addCases (R i) (fun _ => false) v)
    (fun j => Fin.addCases (fun _ => false) (S j) v) u

def joinGraph (G : Graph n) (H : Graph m) : Graph (n+m) :=
  ⟨joinEdge G.red H.red,joinEdge G.blue H.blue⟩

def joinSupport (U : Support n) (V : Support m) : Support (n+m) :=
  fun u => Fin.addCases U V u

def joinInput (U : InputSupport n) (V : InputSupport m) : InputSupport (n+m) :=
  ⟨joinSupport U.red V.red,joinSupport U.blue V.blue⟩

@[simp] theorem joinEdge_LL (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool) (u v : Fin n) :
    joinEdge R S (u.castAdd m) (v.castAdd m) = R u v := by
  simp [joinEdge]
@[simp] theorem joinEdge_LR (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool) (u : Fin n) (v : Fin m) :
    joinEdge R S (u.castAdd m) (v.natAdd n) = false := by
  simp [joinEdge,Fin.addCases_right]
@[simp] theorem joinEdge_RL (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool) (u : Fin m) (v : Fin n) :
    joinEdge R S (u.natAdd n) (v.castAdd m) = false := by
  simp [joinEdge,Fin.addCases_right]
@[simp] theorem joinEdge_RR (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool) (u v : Fin m) :
    joinEdge R S (u.natAdd n) (v.natAdd n) = S u v := by
  simp [joinEdge,Fin.addCases_right]
@[simp] theorem joinSupport_left (U : Support n) (V : Support m) (i : Fin n) :
    joinSupport U V (i.castAdd m)=U i := by simp [joinSupport]
@[simp] theorem joinSupport_right (U : Support n) (V : Support m) (i : Fin m) :
    joinSupport U V (i.natAdd n)=V i := by simp [joinSupport,Fin.addCases_right]

theorem fin_join_cases (v : Fin (n+m)) :
    (∃ u : Fin n, u.castAdd m=v) ∨ (∃ u : Fin m, u.natAdd n=v) := by
  apply Fin.addCases (motive := fun v =>
    (∃ u : Fin n, u.castAdd m=v) ∨ (∃ u : Fin m, u.natAdd n=v)) _ _ v
  · intro u; exact Or.inl ⟨u,rfl⟩
  · intro u; exact Or.inr ⟨u,rfl⟩

theorem walk_join_reflect (G : Graph n) (H : Graph m) (U : Support n) (V : Support m)
    {i j : Nat} {v : Fin (n+m)}
    (h : Walk (joinGraph G H) (joinSupport U V) i j v) :
    Fin.addCases (fun a => Walk G U i j a) (fun b => Walk H V i j b) v := by
  induction h with
  | @start v hv =>
    rcases fin_join_cases v with ⟨a,ha⟩ | ⟨b,hb⟩
    · subst v
      simpa [Walk.start] using (Walk.start (G:=G) (U:=U) (by simpa using hv : U a=true))
    · subst v
      simp only [Fin.addCases_right]
      exact Walk.start (by simpa using hv)
  | @red i j u v hw he ih =>
    rcases fin_join_cases u with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · simp only [Fin.addCases_left] at ih ⊢
      exact Walk.red ih (by simpa [joinGraph] using he)
    · simp [joinGraph] at he
    · simp [joinGraph] at he
    · simp only [Fin.addCases_right] at ih ⊢
      exact Walk.red ih (by simpa [joinGraph] using he)
  | @blue i j u v hw he ih =>
    rcases fin_join_cases u with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases fin_join_cases v with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · simp only [Fin.addCases_left] at ih ⊢
      exact Walk.blue ih (by simpa [joinGraph] using he)
    · simp [joinGraph] at he
    · simp [joinGraph] at he
    · simp only [Fin.addCases_right] at ih ⊢
      exact Walk.blue ih (by simpa [joinGraph] using he)

theorem walk_join_left (G : Graph n) (H : Graph m) (U : Support n) (V : Support m)
    {i j : Nat} {v : Fin n} (h : Walk G U i j v) :
    Walk (joinGraph G H) (joinSupport U V) i j (v.castAdd m) := by
  induction h with
  | start hv => exact Walk.start (by simpa using hv)
  | red _ he ih => exact Walk.red ih (by simpa [joinGraph] using he)
  | blue _ he ih => exact Walk.blue ih (by simpa [joinGraph] using he)

theorem walk_join_right (G : Graph n) (H : Graph m) (U : Support n) (V : Support m)
    {i j : Nat} {v : Fin m} (h : Walk H V i j v) :
    Walk (joinGraph G H) (joinSupport U V) i j (v.natAdd n) := by
  induction h with
  | start hv => exact Walk.start (by simpa using hv)
  | red _ he ih => exact Walk.red ih (by simpa [joinGraph] using he)
  | blue _ he ih => exact Walk.blue ih (by simpa [joinGraph] using he)

theorem joined_input_left_exact (G : Graph n) (H : Graph m) (U : InputSupport n) (V : InputSupport m)
    (i j : Nat) (u : Fin n) :
    inputSet (joinGraph G H) (joinInput U V) i j (u.castAdd m) = inputSet G U i j u := by
  apply Bool.eq_iff_iff.mpr
  rw [inputSet_iff_walk,inputSet_iff_walk]
  constructor
  · intro w
    cases w with
    | red wr =>
      have t := walk_join_reflect G H U.red V.red wr
      exact InputWalk.red (by simpa using t)
    | blue wb =>
      have t := walk_join_reflect G H U.blue V.blue wb
      exact InputWalk.blue (by simpa using t)
  · intro w
    cases w with
    | red wr => exact InputWalk.red (walk_join_left G H U.red V.red wr)
    | blue wb => exact InputWalk.blue (walk_join_left G H U.blue V.blue wb)

theorem joined_input_right_exact (G : Graph n) (H : Graph m) (U : InputSupport n) (V : InputSupport m)
    (i j : Nat) (v : Fin m) :
    inputSet (joinGraph G H) (joinInput U V) i j (v.natAdd n) = inputSet H V i j v := by
  apply Bool.eq_iff_iff.mpr
  rw [inputSet_iff_walk,inputSet_iff_walk]
  constructor
  · intro w
    cases w with
    | red wr =>
      have t := walk_join_reflect G H U.red V.red wr
      exact InputWalk.red (by simpa [Fin.addCases_right] using t)
    | blue wb =>
      have t := walk_join_reflect G H U.blue V.blue wb
      exact InputWalk.blue (by simpa [Fin.addCases_right] using t)
  · intro w
    cases w with
    | red wr => exact InputWalk.red (walk_join_right G H U.red V.red wr)
    | blue wb => exact InputWalk.blue (walk_join_right G H U.blue V.blue wb)

structure Component where
  size : Nat
  graph : Graph size
  input : InputSupport size

def joinComponents (A B : Component) : Component :=
  ⟨A.size+B.size,joinGraph A.graph B.graph,joinInput A.input B.input⟩

def zeroComponent : Component := ⟨0,⟨fun _ _ => false,fun _ _ => false⟩,
  ⟨fun _ => false,fun _ => false⟩⟩

def appendComponents : List Component → Component
  | [] => zeroComponent
  | A::As => joinComponents A (appendComponents As)

def NoHit (C : Component) (i j : Nat) : Prop := ∀ v, inputSet C.graph C.input i j v=false

theorem joined_empty_exact (A B : Component) (i j : Nat) :
    NoHit (joinComponents A B) i j ↔ NoHit A i j ∧ NoHit B i j := by
  constructor
  · intro h
    exact ⟨fun u => (joined_input_left_exact A.graph B.graph A.input B.input i j u).symm.trans
      (h (u.castAdd B.size)), fun v =>
        (joined_input_right_exact A.graph B.graph A.input B.input i j v).symm.trans
        (h (v.natAdd A.size))⟩
  · rintro ⟨ha,hb⟩ v
    rcases fin_join_cases v with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact (joined_input_left_exact A.graph B.graph A.input B.input i j u).trans (ha u)
    · exact (joined_input_right_exact A.graph B.graph A.input B.input i j u).trans (hb u)

theorem appended_empty_exact (As : List Component) (i j : Nat) :
    NoHit (appendComponents As) i j ↔ ∀ C∈As, NoHit C i j := by
  induction As with
  | nil =>
    constructor
    · intro _ C hc; simp at hc
    · intro _ v; exact Fin.elim0 v
  | cons A As ih =>
    change NoHit (joinComponents A (appendComponents As)) i j ↔ _
    rw [joined_empty_exact,ih]
    constructor
    · rintro ⟨h,t⟩ C hc
      rcases List.mem_cons.mp hc with same | rest
      · subst C; exact h
      · exact t C rest
    · intro hh
      exact ⟨hh A (by simp),fun C hc => hh C (List.mem_cons_of_mem _ hc)⟩

theorem appended_budget (As : List Component) :
    (appendComponents As).size=(As.map Component.size).sum := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [appendComponents,joinComponents,ih]

theorem walk_no_seed (G : Graph n) (U : Support n) (h : ∀ u, U u=false)
    {i j : Nat} {w : Fin n} (p : Walk G U i j w) : False := by
  induction p with
  | start hit => rw [h] at hit; contradiction
  | red _ _ ih => exact ih
  | blue _ _ ih => exact ih

theorem input_no_seed (G : Graph n) (U : InputSupport n)
    (hr : ∀ v, U.red v=false) (hb : ∀ v, U.blue v=false) (i j : Nat) (w : Fin n) :
    inputSet G U i j w=false := by
  cases e : inputSet G U i j w
  · rfl
  · exfalso
    obtain hw := (inputSet_iff_walk G U i j w).mp e
    cases hw with
    | red wr => exact walk_no_seed G U.red hr wr
    | blue wb => exact walk_no_seed G U.blue hb wb

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.joined_input_left_exact
#print axioms ILR.G2Jan01.Sparse.joined_input_right_exact
#print axioms ILR.G2Jan01.Sparse.appended_empty_exact
#print axioms ILR.G2Jan01.Sparse.appended_budget
#print axioms ILR.G2Jan01.Sparse.input_no_seed
