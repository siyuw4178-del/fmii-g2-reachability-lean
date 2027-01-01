import G2Jan01StrictBridgeTrace

namespace ILR.G2Jan01.Strict
open Sparse

/-- One literal directed state rail, every consecutive state edge assigned
its actual Boolean color. No macro-edge or implicit weight. -/
def colorPathGraph (n : Nat) (C : Nat→Bool) : Graph n :=
  ⟨fun u v=>decide (v.val=u.val+1)&&C u.val,
   fun u v=>decide (v.val=u.val+1)&&(!C u.val)⟩

def prefRed (C : Nat→Bool) : Nat→Nat
  | 0=>0
  | k+1=>prefRed C k+(if C k then 1 else 0)

def prefBlue (C : Nat→Bool) : Nat→Nat
  | 0=>0
  | k+1=>prefBlue C k+(if C k then 0 else 1)

theorem color_path_edge (C : Nat→Bool) (c : Bool) (u v : Fin n) :
    edge (colorPathGraph n C) c u v=true ↔ v.val=u.val+1 ∧ c=C u.val := by
  cases c <;> simp [edge,colorPathGraph,Bool.not_eq_true]

theorem actual_path_prefix_counts {C : Nat→Bool} {u v : Fin n} {p : List (Step n)}
    (tr : Trace (colorPathGraph n C) u p v) :
    u.val≤v.val ∧ prefRed C v.val=prefRed C u.val+redCount p ∧
      prefBlue C v.val=prefBlue C u.val+blueCount p := by
  induction tr with
  | nil=>simp [redCount,blueCount]
  | @cons u w v c p e tr ih =>
    obtain ⟨wu,col⟩ := (color_path_edge C c u w).1 e
    obtain ⟨ord,hr,hb⟩ := ih
    rw [wu,prefRed,←col] at hr
    rw [wu,prefBlue,←col] at hb
    cases c <;> simp [redCount,blueCount] at hr hb ⊢ <;> omega

theorem actual_path_trace_exists (C : Nat→Bool) (u v : Fin n) (uv : u.val≤v.val) :
    ∃ p,Trace (colorPathGraph n C) u p v := by
  have all : ∀ k : Nat,∀ u v : Fin n,v.val-u.val=k→u.val≤v.val→
      ∃ p,Trace (colorPathGraph n C) u p v := by
    intro k
    induction k with
    | zero=>
      intro u v e le
      have z : u=v := Fin.ext (by omega)
      subst v
      exact ⟨[],.nil _⟩
    | succ k ih =>
      intro u v e le
      let w : Fin n := ⟨u.val+1,by have := v.isLt;omega⟩
      obtain ⟨p,tr⟩ := ih w v (by dsimp[w];omega) (by dsimp[w];omega)
      have ed := (color_path_edge C (C u.val) u w).2 ⟨rfl,rfl⟩
      exact ⟨_,.cons ed tr⟩
  exact all _ u v rfl uv

def rungEdge (R : Fin n→Fin m→Bool) (u v : Fin (n+m)) : Bool :=
  Fin.addCases (fun x=>Fin.addCases (fun _=>false) (R x) v) (fun _=>false) u

/-- Literal I/O rails with real I->O blue rungs; reverse edges absent. -/
def directedLadder (CI CO : Nat→Bool) (R : Fin n→Fin m→Bool) : Graph (n+m) :=
  ⟨(joinGraph (colorPathGraph n CI) (colorPathGraph m CO)).red,
   fun u v=>(joinGraph (colorPathGraph n CI) (colorPathGraph m CO)).blue u v || rungEdge R u v⟩

variable {CI CO : Nat→Bool} {R : Fin n→Fin m→Bool}

@[simp] theorem ladder_LL (c : Bool) (u v : Fin n) :
    edge (directedLadder CI CO R) c (u.castAdd m) (v.castAdd m)=edge (colorPathGraph n CI) c u v := by
  cases c <;> simp [edge,directedLadder,joinGraph,rungEdge]

@[simp] theorem ladder_RR (c : Bool) (u v : Fin m) :
    edge (directedLadder CI CO R) c (u.natAdd n) (v.natAdd n)=edge (colorPathGraph m CO) c u v := by
  cases c <;> simp [edge,directedLadder,joinGraph,rungEdge,Fin.addCases_right]

@[simp] theorem ladder_LR (c : Bool) (u : Fin n) (v : Fin m) :
    edge (directedLadder CI CO R) c (u.castAdd m) (v.natAdd n)=true ↔ c=false ∧ R u v=true := by
  cases c <;> simp [edge,directedLadder,joinGraph,rungEdge,Fin.addCases_right]

@[simp] theorem ladder_RL (c : Bool) (u : Fin m) (v : Fin n) :
    edge (directedLadder CI CO R) c (u.natAdd n) (v.castAdd m)=false := by
  cases c <;> simp [edge,directedLadder,joinGraph,rungEdge,Fin.addCases_right]

/-- All actual traces of the full ladder: stay on one rail, or choose a
unique earlier real rung, never a second rung. Exact physical words
and original edges retained on both sides. -/
theorem ladder_trace_cases {u v : Fin (n+m)} {p : List (Step (n+m))}
    (t : Trace (directedLadder CI CO R) u p v) :
    (∃ x y l,u=x.castAdd m ∧ v=y.castAdd m ∧ p=l.map (liftL m) ∧
      Trace (colorPathGraph n CI) x l y) ∨
    (∃ x y l,u=x.natAdd n ∧ v=y.natAdd n ∧ p=l.map (liftR n) ∧
      Trace (colorPathGraph m CO) x l y) ∨
    (∃ x y i j l r,u=x.castAdd m ∧ v=y.natAdd n ∧
      R i j=true ∧ p=l.map (liftL m)++[(false,j.natAdd n)]++r.map (liftR n) ∧
      Trace (colorPathGraph n CI) x l i ∧ Trace (colorPathGraph m CO) j r y) := by
  induction t with
  | nil v =>
    rcases fin_join_cases v with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨x,x,[],rfl,rfl,rfl,.nil _⟩
    · exact Or.inr (Or.inl ⟨y,y,[],rfl,rfl,rfl,.nil _⟩)
  | @cons u z v c p he tail ih =>
    rcases ih with ⟨z',v',l,rfl,rfl,rfl,tr⟩|
      ⟨z',v',l,rfl,rfl,rfl,tr⟩|⟨z',v',i,j,l,r,rfl,rfl,hR,rfl,tl,tr⟩
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · exact Or.inl ⟨u',v',(c,z')::l,rfl,rfl,rfl,.cons (by simpa using he) tr⟩
      · simp at he
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · obtain ⟨rfl,h⟩ := (ladder_LR c u' z').1 he
        exact Or.inr (Or.inr ⟨u',v',u',z',[],l,rfl,rfl,h,rfl,.nil _,tr⟩)
      · exact Or.inr (Or.inl ⟨u',v',(c,z')::l,rfl,rfl,rfl,.cons (by simpa using he) tr⟩)
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · exact Or.inr (Or.inr ⟨u',v',i,j,(c,z')::l,r,rfl,rfl,hR,rfl,.cons (by simpa using he) tl,tr⟩)
      · simp at he

theorem ladder_lift_left {u v : Fin n} {p : List (Step n)} (t : Trace (colorPathGraph n CI) u p v) :
    Trace (directedLadder CI CO R) (u.castAdd m) (p.map (liftL m)) (v.castAdd m) := by
  induction t with
  | nil=>exact .nil _
  | cons he tr ih=>exact .cons (by simpa using he) ih

theorem ladder_lift_right {u v : Fin m} {p : List (Step m)} (t : Trace (colorPathGraph m CO) u p v) :
    Trace (directedLadder CI CO R) (u.natAdd n) (p.map (liftR n)) (v.natAdd n) := by
  induction t with
  | nil=>exact .nil _
  | cons he tr ih=>exact .cons (by simpa using he) ih

theorem ladder_cross_assemble {u i : Fin n} {j v : Fin m} {l : List (Step n)} {r : List (Step m)}
    (hl : Trace (colorPathGraph n CI) u l i) (hr : Trace (colorPathGraph m CO) j r v)
    (hR : R i j=true) :
    Trace (directedLadder CI CO R) (u.castAdd m)
      (l.map (liftL m)++[(false,j.natAdd n)]++r.map (liftR n)) (v.natAdd n) := by
  have left := ladder_lift_left (CO:=CO) (R:=R) hl
  have right := ladder_lift_right (CI:=CI) (R:=R) hr
  have bridge : Trace (directedLadder CI CO R) (i.castAdd m) [(false,j.natAdd n)] (j.natAdd n) :=
    .cons ((ladder_LR false i j).2 ⟨rfl,hR⟩) (.nil _)
  exact (left.append bridge).append right

/-- Real ladder port phase formula: each actual trace from I0 to O_v
is exactly one earlier real rung with literal prefix I and suffix O.
Both counts have the exact difference P_I+blue+P_O(v)-P_O(j);
no abstract simultaneous multiple output is assumed. Conversely
every such real earlier rung realizes those counts. -/
theorem ladder_port_exact (root : Fin n) (root0 : root.val=0) (v : Fin m)
    (red blue : Nat) :
    (∃ p,Trace (directedLadder CI CO R) (root.castAdd m) p (v.natAdd n) ∧
          redCount p=red ∧ blueCount p=blue) ↔
    ∃ (i : Fin n) (j : Fin m),R i j=true ∧ j.val≤v.val ∧
      red=prefRed CI i.val+(prefRed CO v.val-prefRed CO j.val) ∧
      blue=prefBlue CI i.val+1+(prefBlue CO v.val-prefBlue CO j.val) := by
  constructor
  · rintro ⟨p,tr,rp,bp⟩
    rcases ladder_trace_cases tr with ⟨x,y,l,_,h,_,_⟩|
      ⟨x,y,l,h,_,_,_⟩|⟨x,y,i,j,l,r,hx,hy,hR,e,tl,tq⟩
    · exact False.elim (right_left_ne _ _ h)
    · exact False.elim (left_right_ne _ _ h)
    · have ex : x=root := (leftEmb n m).injective hx.symm
      have ey : y=v := (rightEmb n m).injective hy.symm
      subst x
      subst y
      have hc := actual_path_prefix_counts tl
      have hd := actual_path_prefix_counts tq
      refine ⟨i,j,hR,hd.1,?_⟩
      rw [e] at rp bp
      simp [redCount_append,blueCount_append,redCount,blueCount] at rp bp
      have hR0 := hc.2.1
      have hB0 := hc.2.2
      rw [root0,prefRed] at hR0
      rw [root0,prefBlue] at hB0
      omega
  · rintro ⟨i,j,hR,jv,rr,bb⟩
    obtain ⟨l,tl⟩ := actual_path_trace_exists CI root i (by omega)
    obtain ⟨q,tq⟩ := actual_path_trace_exists CO j v jv
    let p := l.map (liftL m)++[(false,j.natAdd n)]++q.map (liftR n)
    refine ⟨p,ladder_cross_assemble tl tq hR,?_⟩
    have hc := actual_path_prefix_counts tl
    have hd := actual_path_prefix_counts tq
    have hR0 := hc.2.1
    have hB0 := hc.2.2
    rw [root0,prefRed] at hR0
    rw [root0,prefBlue] at hB0
    simp [p,redCount,blueCount]
    omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.actual_path_prefix_counts
#print axioms ILR.G2Jan01.Strict.ladder_trace_cases
#print axioms ILR.G2Jan01.Strict.ladder_cross_assemble
#print axioms ILR.G2Jan01.Strict.ladder_port_exact

