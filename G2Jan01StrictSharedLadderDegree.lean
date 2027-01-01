import G2Jan01StrictSharedLadderTopology

namespace ILR.G2Jan01.Strict
open Sparse
variable {n m : Nat}
variable {CI CO : Nat→Bool} {R : Fin n→Fin m→Bool}

theorem path_edge_out_unique (C : Nat→Bool) (c : Bool) :
    EdgeOutUnique (colorPathGraph n C) c := by
  intro u v w e f
  apply Fin.ext
  have a := ((color_path_edge C c u v).1 e).1
  have b := ((color_path_edge C c u w).1 f).1
  omega

theorem path_edge_in_unique (C : Nat→Bool) (c : Bool) :
    EdgeInUnique (colorPathGraph n C) c := by
  intro v u w e f
  apply Fin.ext
  have a := ((color_path_edge C c u v).1 e).1
  have b := ((color_path_edge C c w v).1 f).1
  omega

/-- Real blue rungs may only use a vacant blue slot; this is checked
on the actual path graphs, not assumed for any uncolored representation. -/
def BlueSlotMatching (CI CO : Nat→Bool) (R : Fin n→Fin m→Bool) : Prop :=
  (∀ i j j',R i j=true→R i j'=true→j=j') ∧
  (∀ i i' j,R i j=true→R i' j=true→i=i') ∧
  (∀ i j,R i j=true→∀ w,edge (colorPathGraph n CI) false i w=false) ∧
  (∀ i j,R i j=true→∀ w,edge (colorPathGraph m CO) false w j=false)

theorem ladder_slot_out_unique (h : BlueSlotMatching CI CO R) (c : Bool) :
    EdgeOutUnique (directedLadder CI CO R) c := by
  intro u v w e f
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
  rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp only [ladder_LL] at e f
    exact congrArg (Fin.castAdd m) (path_edge_out_unique CI c u v w e f)
  · obtain ⟨rfl,g⟩ := (ladder_LR c u w).1 f
    rw [ladder_LL,h.2.2.1 u w g v] at e
    contradiction
  · obtain ⟨rfl,g⟩ := (ladder_LR c u v).1 e
    rw [ladder_LL,h.2.2.1 u v g w] at f
    contradiction
  · exact congrArg (Fin.natAdd n) (h.1 u v w ((ladder_LR c u v).1 e).2 ((ladder_LR c u w).1 f).2)
  · simp at e
  · simp at e
  · simp at f
  · simp only [ladder_RR] at e f
    exact congrArg (Fin.natAdd n) (path_edge_out_unique CO c u v w e f)

theorem ladder_slot_in_unique (h : BlueSlotMatching CI CO R) (c : Bool) :
    EdgeInUnique (directedLadder CI CO R) c := by
  intro v u w e f
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp only [ladder_LL] at e f
    exact congrArg (Fin.castAdd m) (path_edge_in_unique CI c v u w e f)
  · simp at f
  · simp at e
  · simp at e
  · exact congrArg (Fin.castAdd m) (h.2.1 u w v ((ladder_LR c u v).1 e).2 ((ladder_LR c w v).1 f).2)
  · obtain ⟨rfl,g⟩ := (ladder_LR c u v).1 e
    rw [ladder_RR,h.2.2.2 u v g w] at f
    contradiction
  · obtain ⟨rfl,g⟩ := (ladder_LR c w v).1 f
    rw [ladder_RR,h.2.2.2 w v g u] at e
    contradiction
  · simp only [ladder_RR] at e f
    exact congrArg (Fin.natAdd n) (path_edge_in_unique CO c v u w e f)

theorem ladder_no_four : NoFour (directedLadder CI CO R) := by
  intro v iR iB oR oB ir ib ro bo
  change edge (directedLadder CI CO R) true iR v=true at ir
  change edge (directedLadder CI CO R) false iB v=true at ib
  change edge (directedLadder CI CO R) true v oR=true at ro
  change edge (directedLadder CI CO R) false v oB=true at bo
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rcases fin_join_cases iR with ⟨iR,rfl⟩|⟨iR,rfl⟩ <;>
    rcases fin_join_cases iB with ⟨iB,rfl⟩|⟨iB,rfl⟩
    · simp only [ladder_LL] at ir ib
      obtain ⟨a,b⟩ := (color_path_edge CI true iR v).1 ir
      obtain ⟨c,d⟩ := (color_path_edge CI false iB v).1 ib
      have e : iR.val=iB.val := by omega
      rw [e,←d] at b
      contradiction
    · simp at ib
    · simp at ir
    · simp at ir
  · rcases fin_join_cases oR with ⟨oR,rfl⟩|⟨oR,rfl⟩ <;>
    rcases fin_join_cases oB with ⟨oB,rfl⟩|⟨oB,rfl⟩
    · simp at ro
    · simp at ro
    · simp at bo
    · simp only [ladder_RR] at ro bo
      have a := ((color_path_edge CO true v oR).1 ro).2
      have b := ((color_path_edge CO false v oB).1 bo).2
      rw [←b] at a
      contradiction

theorem ladder_restrained (h : BlueSlotMatching CI CO R) :
    Restrained (directedLadder CI CO R) :=
  ⟨ladder_slot_out_unique h true,ladder_slot_in_unique h true,
    ladder_slot_out_unique h false,ladder_slot_in_unique h false,ladder_no_four⟩

/-- Sufficient simple word test for the exact slot matching contract. -/
theorem ladder_red_neighbors_slots
    (fo : ∀ i j j',R i j=true→R i j'=true→j=j')
    (fi : ∀ i i' j,R i j=true→R i' j=true→i=i')
    (co : ∀ i j,R i j=true→i.val+1<n→CI i.val=true)
    (ci : ∀ i j,R i j=true→0<j.val→CO (j.val-1)=true) :
    BlueSlotMatching CI CO R := by
  refine ⟨fo,fi,?_,?_⟩
  · intro i j e w
    by_contra h
    have ht : edge (colorPathGraph n CI) false i w=true := by cases h' : edge (colorPathGraph n CI) false i w <;> simp_all
    obtain ⟨a,b⟩ := (color_path_edge CI false i w).1 ht
    have wlt := w.isLt
    have t := co i j e (by omega)
    rw [t] at b
    contradiction
  · intro i j e w
    by_contra h
    have ht : edge (colorPathGraph m CO) false w j=true := by cases h' : edge (colorPathGraph m CO) false w j <;> simp_all
    obtain ⟨a,b⟩ := (color_path_edge CO false w j).1 ht
    have d : w.val=j.val-1 := by omega
    rw [d,ci i j e (by omega)] at b
    contradiction

theorem ladder_strict_outer_core (h : BlueSlotMatching CI CO R)
    (mono : ∀ i i' j j',R i j=true→R i' j'=true→i.val < i'.val→j.val ≤ j'.val)
    (i : Fin n) (j : Fin m) (e : R i j=true) :
    StrictGraphCore (directedLadder CI CO R) ∧ OuterPolygonCertified (directedLadder CI CO R) := by
  have d := (restrained_iff_numeric _).1 (ladder_restrained h)
  exact ⟨⟨ladder_classA,ladder_weak_connected i j e,d.1,d.2⟩,ladder_outer_polygon mono⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.ladder_restrained
#print axioms ILR.G2Jan01.Strict.ladder_red_neighbors_slots
#print axioms ILR.G2Jan01.Strict.ladder_strict_outer_core
