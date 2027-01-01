import G2Jan01StrictLongCentralEarly

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse ILR.G2Jan01.W1 ILR.G2Jan01.K2Skeleton ILR.G2Jan01.Fiber
variable {d X m : Nat} {G : Graph (cost d X+m)}
set_option maxHeartbeats 0

/-- Monotone condensation charge. All actual equal-charge edges are
internal to the 2d clock; the two masker entries are strictly forward
even though the auxiliary state's storage label is reversed. -/
def rankKey (d X v : Nat) : Nat :=
  if v=4*d+2 then cost d X+1 else if v=4*d+3 then cost d X else
    if d+1≤v ∧ v≤3*d then d+1 else v

def phase (d v : Nat) : Int :=
  (min (v-(d+1)) d : Nat) - ((v-(d+1)-d : Nat):Int)

theorem rank_bound (v : Fin (cost d X)) : rankKey d X v.val<cost d X+2 := by
  have h := v.isLt
  unfold rankKey cost at *
  split_ifs <;> omega

theorem edge_rank (hd : 3≤d) (c : Bool) (u v : Fin (cost d X))
    (h : edge (graph d X) c u v=true) : rankKey d X u.val≤rankKey d X v.val := by
  have hu := u.isLt
  have hv := v.isLt
  cases c
  · change (graph d X).blue u v=true at h
    rw [actual_blue] at h
    unfold B at h
    unfold rankKey cost at *
    rcases h with h|h|h|h|h|h|h|h <;> split_ifs <;> omega
  · change (graph d X).red u v=true at h
    rw [actual_red] at h
    unfold R at h
    unfold rankKey cost at *
    rcases h with h|h|h|h|h|h <;> split_ifs <;> omega

theorem equal_rank_phase (hd : 3≤d) (c : Bool) (u v : Fin (cost d X))
    (h : edge (graph d X) c u v=true) (eq : rankKey d X u.val=rankKey d X v.val) :
    phase d v.val-phase d u.val=(if c then 1 else -1) := by
  have hu := u.isLt
  have hv := v.isLt
  unfold rankKey cost at eq
  cases c
  · change (graph d X).blue u v=true at h
    rw [actual_blue] at h
    unfold B at h
    dsimp
    unfold phase
    unfold cost at hu hv
    rcases h with h|h|h|h|h|h|h|h <;> split_ifs at eq <;> omega
  · change (graph d X).red u v=true at h
    rw [actual_red] at h
    unfold R cost at h
    dsimp
    unfold phase
    unfold cost at hu hv
    rcases h with h|h|h|h|h|h <;> split_ifs at eq <;> omega

def fullRank (d X v : Nat) : Nat :=
  if v<cost d X then rankKey d X v else cost d X+2

theorem full_rank_left (u : Fin (cost d X)) :
    fullRank d X (u.castAdd m).val=rankKey d X u.val := by
  simp [fullRank,u.isLt]

theorem full_rank_right (u : Fin m) : fullRank d X (u.natAdd (cost d X)).val=cost d X+2 := by
  unfold fullRank
  rw [if_neg (by simp <;> omega)]

theorem full_edge_rank (hd : 3≤d) (C : CentralExtension G) (c : Bool) (u v : Fin (cost d X+m))
    (h : edge G c u v=true) : fullRank d X u.val≤fullRank d X v.val := by
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [full_rank_left,full_rank_left]
    exact edge_rank hd c u v ((C.left c u v).symm.trans h)
  · rw [full_rank_left,full_rank_right]
    exact (rank_bound u).le
  · rw [C.noReturn c u v] at h
    contradiction
  · rw [full_rank_right,full_rank_right]

theorem full_rank_phase (hd : 3≤d) (C : CentralExtension G) (c : Bool) (u v : Fin (cost d X+m))
    (h : edge G c u v=true) (eq : fullRank d X u.val=fullRank d X v.val)
    (bound : fullRank d X u.val<cost d X+2) :
    phase d v.val-phase d u.val=(if c then 1 else -1) := by
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [full_rank_left,full_rank_left] at eq
    exact equal_rank_phase hd c u v ((C.left c u v).symm.trans h) eq
  · rw [full_rank_right] at eq
    omega
  · rw [full_rank_right] at bound
    omega
  · rw [full_rank_right] at bound
    omega

theorem trace_rank_nondec (hd : 3≤d) (C : CentralExtension G) {u v : Fin (cost d X+m)} {p}
    (tr : Trace G u p v) : fullRank d X u.val≤fullRank d X v.val := by
  induction tr with
  | nil=>rfl
  | @cons u z v c p e tr ih=>exact (full_edge_rank hd C c u z e).trans ih

theorem trace_rank_balance (hd : 3≤d) (C : CentralExtension G) {u v : Fin (cost d X+m)} {p}
    (tr : Trace G u p v) (eq : fullRank d X u.val=fullRank d X v.val)
    (bound : fullRank d X u.val<cost d X+2) :
    (redCount p:Int)-(blueCount p:Int)=phase d v.val-phase d u.val := by
  induction tr with
  | nil=>simp [redCount,blueCount]
  | @cons u z v c p e tr ih=>
    have h1 := full_edge_rank hd C c u z e
    have h2 := trace_rank_nondec hd C tr
    have mid : fullRank d X u.val=fullRank d X z.val := by omega
    have ph := full_rank_phase hd C c u z e mid bound
    have tail := ih (by omega) (by omega)
    cases c <;> simp [redCount,blueCount] at * <;> omega

theorem left_circle_balanced (hd : 3≤d) (C : CentralExtension G) (S : Circle G)
    (left : S.root.val<cost d X) : redCount S.trace=blueCount S.trace := by
  have bound : fullRank d X S.root.val<cost d X+2 := by
    unfold fullRank
    rw [if_pos left]
    exact rank_bound (⟨S.root.val,left⟩ : Fin (cost d X))
  have h := trace_rank_balance hd C S.simple.2.1 rfl bound
  omega

/-- Outside the central block, each genuinely cyclic SCC must be a
rank-two theta SCC. This is a separate *original graph* condition,
not a redefinition of paper ClassA. -/
def OutsideRankTwo (G : Graph (cost d X+m)) : Prop :=
  ∀ x (S : Circle G),CycleAt G x S→cost d X≤S.root.val→RankTwo G x

theorem full_classA (hd : 3≤d) (C : CentralExtension G) (outside : OutsideRankTwo G) :
    W1.ClassA G := by
  intro x y p tr ns nrx nry between S T cS cT
  have hlS : S.root.val<cost d X := by
    by_contra! notLeft
    exact nrx (outside x S cS notLeft)
  have hlT : T.root.val<cost d X := by
    by_contra! notLeft
    exact nry (outside y T cT notLeft)
  have bS := left_circle_balanced hd C S hlS
  have bT := left_circle_balanced hd C T hlT
  unfold detN circleVector
  simp [Fiber.height,Fiber.inc,bS,bT]

theorem from_root_weak {u v : Fin (cost d X)} (p : Walk (graph d X) (single u) x y v) :
    WeakReach (graph d X) u v := by
  induction p with
  | @start w h=>
    have e : w=u := by simpa [single] using h
    subst w;exact .refl _
  | red _ e ih=> exact .trans ih (.edge (Or.inl e))
  | blue _ e ih=>exact .trans ih (.edge (Or.inr (Or.inl e)))

theorem central_weak_connected (hd : 3≤d) (fit : d+2≤X) :
    WeaklyConnected (graph d X) := by
  have a : ∀ v : Fin (cost d X),WeakReach (graph d X) root v := by
    intro v
    by_cases h : v=target
    · subst v
      exact from_root_weak (target_hit hd 0)
    · obtain ⟨x,y,e⟩ := every_early hd fit v h
      exact from_root_weak (early_walk hd fit v e)
  intro u v
  exact .trans (weak_symm (a u)) (a v)

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.trace_rank_balance
#print axioms ILR.G2Jan01.Strict.LongCentral.left_circle_balanced
#print axioms ILR.G2Jan01.Strict.LongCentral.full_classA
#print axioms ILR.G2Jan01.Strict.LongCentral.central_weak_connected

