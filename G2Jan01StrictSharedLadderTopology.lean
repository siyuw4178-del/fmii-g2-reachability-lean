import G2Jan01StrictSharedLadderTrace
import G2Jan01StrictRailProps

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton
variable {n m : Nat}
variable {CI CO : Nat→Bool} {R : Fin n→Fin m→Bool}

/-- Placing one path forward and the other backward on one convex boundary. -/
def ladderKey (v : Fin (n+m)) : Nat :=
  Fin.addCases (fun u : Fin n=>u.val) (fun w : Fin m=>n+m-1-w.val) v

@[simp] theorem ladder_key_left (u : Fin n) :
    ladderKey (u.castAdd m)=u.val := by simp [ladderKey]

@[simp] theorem ladder_key_right (v : Fin m) :
    ladderKey (v.natAdd n)=n+m-1-v.val := by simp [ladderKey]

theorem ladder_undir_cases (u v : Fin (n+m))
    (h : UndirEdge (directedLadder CI CO R) u v) :
    ladderKey u+1=ladderKey v ∨ ladderKey v+1=ladderKey u ∨
    (∃ i j,u=i.castAdd m ∧ v=j.natAdd n ∧ R i j=true) ∨
    (∃ i j,v=i.castAdd m ∧ u=j.natAdd n ∧ R i j=true) := by
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · have h' : UndirEdge (colorPathGraph n CI) u v := by
      simpa [UndirEdge,directedLadder,joinGraph,rungEdge] using h
    unfold UndirEdge colorPathGraph at h'
    simp at h'
    simp
    omega
  · have h' : R u v=true := by
      simpa [UndirEdge,directedLadder,joinGraph,rungEdge,Fin.addCases_right] using h
    exact Or.inr (Or.inr (Or.inl ⟨u,v,rfl,rfl,h'⟩))
  · have h' : R v u=true := by
      simpa [UndirEdge,directedLadder,joinGraph,rungEdge,Fin.addCases_right] using h
    exact Or.inr (Or.inr (Or.inr ⟨v,u,rfl,rfl,h'⟩))
  · have h' : UndirEdge (colorPathGraph m CO) u v := by
      simpa [UndirEdge,directedLadder,joinGraph,rungEdge,Fin.addCases_right] using h
    unfold UndirEdge colorPathGraph at h'
    simp at h'
    simp
    have hu := u.isLt
    have hv := v.isLt
    omega

/-- Monotone rungs, not mere graph treewidth, certify an actual noncrossing
cyclic ordering. The literal rail edges are consecutive in this ordering. -/
def ladderPolygon (hmono : ∀ i i' j j', R i j=true→R i' j'=true→
    i.val < i'.val→j.val ≤ j'.val) : PolygonOrder (directedLadder CI CO R) where
  key := ladderKey
  injective := by
    intro u v h
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    simp only [ladder_key_left,ladder_key_right] at h
    · congr 1
      exact Fin.ext h
    · have hu := u.isLt
      have hv := v.isLt
      omega
    · have hu := u.isLt
      have hv := v.isLt
      omega
    · congr 1
      apply Fin.ext
      have hu := u.isLt
      have hv := v.isLt
      omega
  bound := by
    intro u
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    simp only [ladder_key_left,ladder_key_right]
    · have hu := u.isLt
      omega
    · have hu := u.isLt
      omega
  noCross := by
    intro u v x y ux vy uv vx xy
    rcases ladder_undir_cases u x ux with adj|adj|⟨i,j,rfl,rfl,e⟩|⟨i,j,rfl,rfl,e⟩
    · omega
    · omega
    · rcases ladder_undir_cases v y vy with adj|adj|⟨i',j',rfl,rfl,e'⟩|⟨i',j',rfl,rfl,e'⟩
      · omega
      · omega
      · simp only [ladder_key_left,ladder_key_right] at uv vx xy
        have le := hmono i i' j j' e e' uv
        have hi := i.isLt
        have hi' := i'.isLt
        have hj := j.isLt
        have hj' := j'.isLt
        omega
      · simp only [ladder_key_left,ladder_key_right] at uv vx xy
        have hi := i.isLt
        have hi' := i'.isLt
        have hj := j.isLt
        have hj' := j'.isLt
        omega
    · simp only [ladder_key_left,ladder_key_right] at uv vx xy
      have hi := i.isLt
      have hj := j.isLt
      omega

theorem ladder_outer_polygon (hmono : ∀ i i' j j', R i j=true→R i' j'=true→
    i.val < i'.val→j.val ≤ j'.val) :
    OuterPolygonCertified (directedLadder CI CO R) :=
  ⟨ladderPolygon hmono⟩

theorem ladder_edge_advance (c : Bool) (u v : Fin (n+m))
    (e : edge (directedLadder CI CO R) c u v=true) : u.val<v.val := by
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [ladder_LL] at e
    have h := ((color_path_edge CI c u v).1 e).1
    simp
    omega
  · have hu := u.isLt
    simp
    omega
  · simp at e
  · rw [ladder_RR] at e
    have h := ((color_path_edge CO c u v).1 e).1
    simp
    omega

theorem ladder_trace_advance {u v : Fin (n+m)} {p : List (Step (n+m))}
    (tr : Trace (directedLadder CI CO R) u p v) : u.val+p.length≤v.val := by
  induction tr with
  | nil=>simp
  | cons e t ih=>
    have h := ladder_edge_advance _ _ _ e
    simp only [List.length_cons]
    omega

theorem ladder_no_circle (C : Circle (directedLadder CI CO R)) : False := by
  have e := ladder_trace_advance C.simple.2.1
  have pos := C.simple.1
  omega

theorem ladder_classA : ClassA (directedLadder CI CO R) := by
  intro u v p tr ne rk1 rk2 ht C D hc hd
  exact False.elim (ladder_no_circle C)

theorem rail_weak_path (C : Nat→Bool) (u v : Fin n) :
    WeakReach (colorPathGraph n C) u v := by
  by_cases le : u.val≤v.val
  · obtain ⟨p,h⟩ := actual_path_trace_exists C u v le
    exact trace_weak h
  · obtain ⟨p,h⟩ := actual_path_trace_exists C v u (by omega)
    exact weak_symm (trace_weak h)

theorem ladder_weak_connected (i : Fin n) (j : Fin m) (hR : R i j=true) :
    WeaklyConnected (directedLadder CI CO R) := by
  have across : WeakReach (directedLadder CI CO R) (i.castAdd m) (j.natAdd n) :=
    trace_weak (ladder_cross_assemble (CI:=CI) (CO:=CO) (.nil i) (.nil j) hR)
  have left : ∀ u v : Fin n,WeakReach (directedLadder CI CO R) (u.castAdd m) (v.castAdd m) := by
    intro u v
    by_cases le : u.val≤v.val
    · obtain ⟨p,t⟩ := actual_path_trace_exists CI u v le
      exact trace_weak (ladder_lift_left t)
    · obtain ⟨p,t⟩ := actual_path_trace_exists CI v u (by omega)
      exact weak_symm (trace_weak (ladder_lift_left t))
  have right : ∀ u v : Fin m,WeakReach (directedLadder CI CO R) (u.natAdd n) (v.natAdd n) := by
    intro u v
    by_cases le : u.val≤v.val
    · obtain ⟨p,t⟩ := actual_path_trace_exists CO u v le
      exact trace_weak (ladder_lift_right t)
    · obtain ⟨p,t⟩ := actual_path_trace_exists CO v u (by omega)
      exact weak_symm (trace_weak (ladder_lift_right t))
  intro u v
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact left u v
  · exact .trans (left u i) (.trans across (right j v))
  · exact .trans (right u j) (.trans (weak_symm across) (left i v))
  · exact right u v

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.ladder_outer_polygon
#print axioms ILR.G2Jan01.Strict.ladder_no_circle
#print axioms ILR.G2Jan01.Strict.ladder_classA
#print axioms ILR.G2Jan01.Strict.ladder_weak_connected
