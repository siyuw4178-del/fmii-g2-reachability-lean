import G2Jan01StrictClockMaskWhole

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse

/-- §7 sharp construction. All counts use original physical states;
X is the last red-address coordinate with the input step excluded. -/
def cost (d X : Nat) := 5*d+5+X

def R (d X u v : Nat) : Prop :=
    (u=d ∧ v=d+1) ∨
    (d+1≤u ∧ u<2*d+1 ∧ v=u+1) ∨
    (3*d+2≤u ∧ u<4*d+2 ∧ v=u+1) ∨
    (u=0 ∧ v=4*d+4) ∨
    (4*d+4≤u ∧ u<5*d+5 ∧ v=u+1) ∨
    (6*d+6≤u ∧ v=u+1 ∧ v<cost d X)

def B (d u v : Nat) : Prop :=
    (u<d ∧ v=u+1) ∨
    (2*d+1≤u ∧ u<3*d ∧ v=u+1) ∨
    (u=3*d ∧ v=d+1) ∨
    (u=2*d ∧ v=3*d+1) ∨
    (u=d ∧ v=3*d+2) ∨
    (u=4*d+4 ∧ v=4*d+3) ∨
    (u=4*d+3 ∧ v=4*d+2) ∨
    (5*d+5≤u ∧ u<6*d+6 ∧ v=u+1)

noncomputable def graph (d X : Nat) : Graph (cost d X) := by
  classical exact ⟨fun u v=>decide (R d X u.val v.val),fun u v=>decide (B d u.val v.val)⟩
abbrev root : Fin (cost d X) := ⟨0,by unfold cost;omega⟩
abbrev target : Fin (cost d X) := ⟨3*d+1,by unfold cost;omega⟩
abbrev mask : Fin (cost d X) := ⟨4*d+2,by unfold cost;omega⟩
noncomputable def inputs (d X : Nat) : Inputs (cost d X) 1 := fun _=>⟨single root,empty⟩

theorem actual_red (u v : Fin (cost d X)) :
    (graph d X).red u v=true ↔ R d X u.val v.val := by classical simp [graph]
theorem actual_blue (u v : Fin (cost d X)) :
    (graph d X).blue u v=true ↔ B d u.val v.val := by classical simp [graph]

theorem restrained (hd : 3≤d) : Restrained (graph d X) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w h e
    rw [actual_red] at h e
    apply Fin.ext
    unfold R cost at h e
    rcases h with h|h|h|h|h|h <;> rcases e with e|e|e|e|e|e <;> omega
  · intro v u w h e
    rw [actual_red] at h e
    apply Fin.ext
    unfold R cost at h e
    rcases h with h|h|h|h|h|h <;> rcases e with e|e|e|e|e|e <;> omega
  · intro u v w h e
    rw [actual_blue] at h e
    apply Fin.ext
    unfold B at h e
    rcases h with h|h|h|h|h|h|h|h <;> rcases e with e|e|e|e|e|e|e|e <;> omega
  · intro v u w h e
    rw [actual_blue] at h e
    apply Fin.ext
    unfold B at h e
    rcases h with h|h|h|h|h|h|h|h <;> rcases e with e|e|e|e|e|e|e|e <;> omega
  · intro v ir ib orr ob ri bi ro bo
    rw [actual_red] at ri ro
    rw [actual_blue] at bi bo
    unfold R cost at ri ro
    unfold B at bi bo
    rcases ro with ro|ro|ro|ro|ro|ro <;>
      rcases bo with bo|bo|bo|bo|bo|bo|bo|bo
    all_goals try omega
    all_goals rcases ri with ri|ri|ri|ri|ri|ri
    all_goals try omega
    all_goals rcases bi with bi|bi|bi|bi|bi|bi|bi|bi
    all_goals omega

/-- All reachable coordinate possibilities for the literal central graph.
The sole potentially cyclic states are the actual 2d clock vertices. -/
def Info (d X v x y : Nat) : Prop :=
  (v=0 ∧ x=0 ∧ y=0) ∨
  (1≤v ∧ v≤d ∧ x=0 ∧ y=v) ∨
  (∃ t j, j<2*d ∧ v=d+1+j ∧
    x=1+min j d+d*t ∧ y=d+(j-d)+d*t) ∨
  (v=3*d+1 ∧ ∃ t, x=d+d*t ∧ y=d+1+d*t) ∨
  (3*d+2≤v ∧ v≤4*d+2 ∧ x=v-(3*d+2) ∧ y=d+1) ∨
  (v=4*d+2 ∧ x=1 ∧ y=2) ∨
  (v=4*d+3 ∧ x=1 ∧ y=1) ∨
  (4*d+4≤v ∧ v≤5*d+5 ∧ x=v-(4*d+3) ∧ y=0) ∨
  (5*d+6≤v ∧ v≤6*d+6 ∧ x=d+2 ∧ y=v-(5*d+5)) ∨
  (6*d+7≤v ∧ v<cost d X ∧ x=v-(5*d+4) ∧ y=d+1)

theorem info_red (hd : 3≤d) (q : Info d X u x y) (e : R d X u v) :
    Info d X v (x+1) y := by
  unfold R at e
  unfold Info at q ⊢
  rcases q with q|q|⟨t,j,js,ju,jx,jy⟩|⟨q,t,qx,qy⟩|q|q|q|q|q|q
  all_goals rcases e with e|e|e|e|e|e
  all_goals try (exfalso;omega)
  all_goals try (first | (left;omega) | (right;left;omega) | (right;right;right;right;left;omega) | (right;right;right;right;right;right;right;left;omega) | (right;right;right;right;right;right;right;right;right;omega))
  · right;right;left
    exact ⟨0,0,by omega,by omega,by simp;omega,by simp;omega⟩
  · right;right;left
    refine ⟨t,j+1,by omega,by omega,?_,?_⟩ <;> omega

theorem info_blue (hd : 3≤d) (q : Info d X u x y) (e : B d u v) :
    Info d X v x (y+1) := by
  unfold B at e
  unfold Info at q ⊢
  rcases q with q|q|⟨t,j,js,ju,jx,jy⟩|⟨q,t,qx,qy⟩|q|q|q|q|q|q
  all_goals rcases e with e|e|e|e|e|e|e|e
  all_goals try (exfalso;omega)
  all_goals try (first | (right;left;omega) | (right;right;right;right;left;omega) | (right;right;right;right;right;left;omega) | (right;right;right;right;right;right;left;omega) | (right;right;right;right;right;right;right;right;left;omega))
  · right;right;left
    refine ⟨t,j+1,by omega,by omega,?_,?_⟩ <;> omega
  · right;right;left
    refine ⟨t+1,0,by omega,by omega,?_,?_⟩ <;> simp [Nat.mul_succ] <;> omega
  · right;right;right;left
    exact ⟨by omega,t,by omega,by omega⟩

theorem walk_sound (hd : 3≤d) {v : Fin (cost d X)}
    (p : Walk (graph d X) (single root) x y v) : Info d X v.val x y := by
  induction p with
  | @start w h=>
    have e : w=root := by simpa [single] using h
    simp [e,Info]
  | red _ e ih=>exact info_red hd ih ((actual_red _ _).mp e)
  | blue _ e ih=>exact info_blue hd ih ((actual_blue _ _).mp e)

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.restrained
#print axioms ILR.G2Jan01.Strict.LongCentral.walk_sound

