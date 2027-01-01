import G2Jan01StrictOuterBridge
import G2Jan01StrictRootReach

namespace ILR.G2Jan01.Strict
open Sparse
variable {n m : Nat} {G : Graph n} {H : Graph m}
variable {a : Fin n} {b : Fin m} {red : Bool}

@[simp] theorem bridge_edge_LL (c : Bool) (u v : Fin n) :
    edge (oneBridgeGraph G H a b red) c (u.castAdd m) (v.castAdd m) = edge G c u v := by
  cases c <;> simp [edge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne]

@[simp] theorem bridge_edge_RR (c : Bool) (u v : Fin m) :
    edge (oneBridgeGraph G H a b red) c (u.natAdd n) (v.natAdd n) = edge H c u v := by
  cases c <;> simp [edge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne]

@[simp] theorem bridge_edge_LR (c : Bool) (u : Fin n) (v : Fin m) :
    edge (oneBridgeGraph G H a b red) c (u.castAdd m) (v.natAdd n)=true ↔
    u=a ∧ v=b ∧ c=red := by
  cases c <;> cases red <;> simp [edge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne]

@[simp] theorem bridge_edge_RL (c : Bool) (u : Fin m) (v : Fin n) :
    edge (oneBridgeGraph G H a b red) c (u.natAdd n) (v.castAdd m)=false := by
  cases c <;> simp [edge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne]

def liftL (m : Nat) : Step n→Step (n+m) := fun x=>(x.1,x.2.castAdd m)
def liftR (n : Nat) : Step m→Step (n+m) := fun x=>(x.1,x.2.natAdd n)

@[simp] theorem red_liftL (p : List (Step n)) : redCount (p.map (liftL m))=redCount p := by
  induction p with
  | nil=>rfl
  | cons hd tl ih => simp [liftL,redCount,ih]

@[simp] theorem blue_liftL (p : List (Step n)) : blueCount (p.map (liftL m))=blueCount p := by
  induction p with
  | nil=>rfl
  | cons hd tl ih => simp [liftL,blueCount,ih]

@[simp] theorem red_liftR (p : List (Step m)) : redCount (p.map (liftR n))=redCount p := by
  induction p with
  | nil=>rfl
  | cons hd tl ih => simp [liftR,redCount,ih]

@[simp] theorem blue_liftR (p : List (Step m)) : blueCount (p.map (liftR n))=blueCount p := by
  induction p with
  | nil=>rfl
  | cons hd tl ih => simp [liftR,blueCount,ih]

/-- Every actual trace in the joined graph is left-only, right-only, or
crosses the sole physical bridge exactly once. The actual words, endpoints,
and both colors are retained, not merely their lengths. -/
theorem bridge_trace_cases {u v : Fin (n+m)} {p : List (Step (n+m))}
    (t : Trace (oneBridgeGraph G H a b red) u p v) :
    (∃ x y l,u=x.castAdd m ∧ v=y.castAdd m ∧ p=l.map (liftL m) ∧ Trace G x l y) ∨
    (∃ x y l,u=x.natAdd n ∧ v=y.natAdd n ∧ p=l.map (liftR n) ∧ Trace H x l y) ∨
    (∃ x y l r,u=x.castAdd m ∧ v=y.natAdd n ∧
      p=l.map (liftL m)++[(red,b.natAdd n)]++r.map (liftR n) ∧
      Trace G x l a ∧ Trace H b r y) := by
  induction t with
  | nil v =>
    rcases fin_join_cases v with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨x,x,[],rfl,rfl,rfl,.nil _⟩
    · exact Or.inr (Or.inl ⟨y,y,[],rfl,rfl,rfl,.nil _⟩)
  | @cons u z v c p he tail ih =>
    rcases ih with ⟨z',v',l,rfl,rfl,rfl,tr⟩|
      ⟨z',v',l,rfl,rfl,rfl,tr⟩|⟨z',v',l,r,rfl,rfl,rfl,tl,tr⟩
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · exact Or.inl ⟨u',v',(c,z')::l,rfl,rfl,rfl,.cons (by simpa using he) tr⟩
      · simp at he
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · obtain ⟨rfl,rfl,rfl⟩ := (bridge_edge_LR c u' z').1 he
        exact Or.inr (Or.inr ⟨_,v',[],l,rfl,rfl,rfl,.nil _,tr⟩)
      · exact Or.inr (Or.inl ⟨u',v',(c,z')::l,rfl,rfl,rfl,.cons (by simpa using he) tr⟩)
    · rcases fin_join_cases u with ⟨u',rfl⟩|⟨u',rfl⟩
      · exact Or.inr (Or.inr ⟨u',v',(c,z')::l,r,rfl,rfl,rfl,.cons (by simpa using he) tl,tr⟩)
      · simp at he

theorem bridge_trace_factor {u : Fin n} {v : Fin m} {p : List (Step (n+m))}
    (t : Trace (oneBridgeGraph G H a b red) (u.castAdd m) p (v.natAdd n)) :
    ∃ l r,Trace G u l a ∧ Trace H b r v ∧
      p=l.map (liftL m)++[(red,b.natAdd n)]++r.map (liftR n) := by
  rcases bridge_trace_cases t with ⟨x,y,l,_,h,_,_⟩|
    ⟨x,y,l,h,_,_,_⟩|⟨x,y,l,r,hu,hv,eq,tl,tr⟩
  · exact False.elim ((right_left_ne y v) h)
  · exact False.elim ((left_right_ne u x) h)
  · have ex : x=u := by simpa using hu.symm
    have ey : y=v := by simpa using hv.symm
    subst x
    subst y
    exact ⟨l,r,tl,tr,eq⟩

theorem lift_trace_left {u v : Fin n} {p : List (Step n)} (t : Trace G u p v) :
    Trace (oneBridgeGraph G H a b red) (u.castAdd m) (p.map (liftL m)) (v.castAdd m) := by
  induction t with
  | nil=>exact .nil _
  | cons he tr ih=> exact .cons (by simpa using he) ih

theorem lift_trace_right {u v : Fin m} {p : List (Step m)} (t : Trace H u p v) :
    Trace (oneBridgeGraph G H a b red) (u.natAdd n) (p.map (liftR n)) (v.natAdd n) := by
  induction t with
  | nil=>exact .nil _
  | cons he tr ih=> exact .cons (by simpa using he) ih

theorem bridge_trace_assemble {u : Fin n} {v : Fin m}
    {l : List (Step n)} {r : List (Step m)} (tl : Trace G u l a) (tr : Trace H b r v) :
    Trace (oneBridgeGraph G H a b red) (u.castAdd m)
      (l.map (liftL m)++[(red,b.natAdd n)]++r.map (liftR n)) (v.natAdd n) := by
  have le : Trace (oneBridgeGraph G H a b red) (u.castAdd m) (l.map (liftL m)) (a.castAdd m) :=
    lift_trace_left tl
  have ri : Trace (oneBridgeGraph G H a b red) (b.natAdd n) (r.map (liftR n)) (v.natAdd n) :=
    lift_trace_right tr
  have bd : Trace (oneBridgeGraph G H a b red) (a.castAdd m) [(red,b.natAdd n)] (b.natAdd n) :=
    .cons ((bridge_edge_LR red a b).2 ⟨rfl,rfl,rfl⟩) (.nil _)
  exact (le.append bd).append ri

/-- Exact two-color charge at the real bridge. This is the contract for
serial rail gadgets: blue bridge gives exactly one additional blue step. -/
theorem bridge_trace_counts {u : Fin n} {v : Fin m} {p : List (Step (n+m))}
    (t : Trace (oneBridgeGraph G H a b red) (u.castAdd m) p (v.natAdd n)) :
    ∃ l r,Trace G u l a ∧ Trace H b r v ∧
      redCount p=redCount l+redCount r+(if red then 1 else 0) ∧
      blueCount p=blueCount l+blueCount r+(if red then 0 else 1) := by
  obtain ⟨l,r,tl,tr,eq⟩ := bridge_trace_factor t
  refine ⟨l,r,tl,tr,?_⟩
  rw [eq]
  cases red <;> simp [redCount,blueCount] <;> omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.bridge_trace_cases
#print axioms ILR.G2Jan01.Strict.bridge_trace_factor
#print axioms ILR.G2Jan01.Strict.bridge_trace_assemble
#print axioms ILR.G2Jan01.Strict.bridge_trace_counts

