import G2Jan01StrictBridgeProps

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01
open ILR.G2Jan01.Sparse
open ILR.G2Jan01.Strict

/-- Literal W1 short-clock/early-mask block:
0=root, 1=c, 2=d, 3=A1, 4=A0, 5=target; physical
red spine depth x is vertex x+3 (x≥3). There are T+1
private blue ports, at depths base+4i, i=0,...,T. -/
def maskStart (base T pad : Nat) := base+4*T+pad+4
def cost (base T pad : Nat) := maskStart base T pad+4+2*T
def port (base i : Nat) := base+4*i+3
def maskEntry (i : Nat) := if i=0 then 3 else 2*i+2
def redMask (j : Nat) : Prop := 3≤j ∧ (j=3 ∨ j%2=0)

theorem entry_red (i : Nat) : redMask (maskEntry i) := by
  unfold maskEntry redMask
  split <;> omega

theorem entry_inj : Function.Injective maskEntry := by
  intro i j e
  unfold maskEntry at e
  split at e <;> split at e <;> omega

theorem entry_bound {i T : Nat} (h : i≤T) : maskEntry i<4+2*T := by
  unfold maskEntry
  split <;> omega

/-- Literal physical red/blue edges, no extra input labels,
no artificial competing paths or compressed edges. -/
def RedArc (base T pad u v : Nat) : Prop :=
    (u=0 ∧ v=1) ∨
    (u=1 ∧ v=2) ∨
    (u=4 ∧ v=3) ∨
    (u=2 ∧ v=6) ∨
    (6≤u ∧ v=u+1 ∧ v<maskStart base T pad) ∨
    (maskStart base T pad≤u ∧ v=u+1 ∧ redMask (v-maskStart base T pad))

def BlueArc (base T pad u v : Nat) : Prop :=
    (u=1 ∧ v=maskStart base T pad) ∨
    (u=2 ∧ v=3) ∨
    (u=3 ∧ v=4) ∨
    (u=4 ∧ v=5) ∨
    (maskStart base T pad≤u ∧ v=u+1 ∧ ¬redMask (v-maskStart base T pad)) ∨
    (∃ i≤T,u=port base i ∧ v=maskStart base T pad+maskEntry i)

noncomputable def graph (base T pad : Nat) : Graph (cost base T pad) := by
  classical exact ⟨fun u v=>decide (RedArc base T pad u.val v.val),
    fun u v=>decide (BlueArc base T pad u.val v.val)⟩

theorem actual_red (u v : Fin (cost base T pad)) :
    (graph base T pad).red u v=true ↔ RedArc base T pad u.val v.val := by classical simp [graph]
theorem actual_blue (u v : Fin (cost base T pad)) :
    (graph base T pad).blue u v=true ↔ BlueArc base T pad u.val v.val := by classical simp [graph]

abbrev root : Fin (cost base T pad) := ⟨0,by unfold cost maskStart;omega⟩

noncomputable def inputs (base T pad : Nat) : Inputs (cost base T pad) 1 :=
  fun _=>⟨single root,empty⟩

theorem red_out_unique (base T pad : Nat) (hb : 4≤base) :
    OutUnique (graph base T pad).red := by
  intro u v w hu hw
  apply Fin.ext
  rw [actual_red] at hu hw
  unfold RedArc at hu hw
  unfold maskStart at *
  rcases hu with hu|hu|hu|hu|hu|hu <;> rcases hw with hw|hw|hw|hw|hw|hw <;> omega

theorem red_in_unique (base T pad : Nat) (hb : 4≤base) :
    InUnique (graph base T pad).red := by
  intro v u w hu hw
  apply Fin.ext
  rw [actual_red] at hu hw
  unfold RedArc at hu hw
  unfold maskStart at *
  rcases hu with hu|hu|hu|hu|hu|hu <;> rcases hw with hw|hw|hw|hw|hw|hw <;> omega

theorem blue_out_unique (base T pad : Nat) (hb : 4≤base) :
    OutUnique (graph base T pad).blue := by
  intro u v w hu hw
  apply Fin.ext
  rw [actual_blue] at hu hw
  unfold BlueArc at hu hw
  unfold maskStart at *
  rcases hu with hu|hu|hu|hu|hu|⟨i,hi,hu,hv⟩ <;>
    rcases hw with hw|hw|hw|hw|hw|⟨j,hj,hw,hw'⟩
  all_goals try omega
  all_goals try ((try simp only [port,maskStart] at *);omega)
  have e : i=j := by unfold port at *;omega
  rw [e] at hv
  omega

theorem blue_in_unique (base T pad : Nat) (hb : 4≤base) :
    InUnique (graph base T pad).blue := by
  intro v u w hu hw
  apply Fin.ext
  rw [actual_blue] at hu hw
  unfold BlueArc at hu hw
  rcases hu with hu|hu|hu|hu|hu|⟨i,hi,hu,hv⟩ <;>
    rcases hw with hw|hw|hw|hw|hw|⟨j,hj,hw,hw'⟩
  all_goals try omega
  all_goals try ((try simp only [port,maskStart] at *); omega)
  all_goals try (simp only [maskEntry,port,maskStart] at *; split_ifs at * <;> omega)
  · have red := entry_red j
    have same : v.val-maskStart base T pad=maskEntry j := by omega
    exact False.elim (hu.2.2 (by simpa only [same] using red))
  · have red := entry_red i
    have same : v.val-maskStart base T pad=maskEntry i := by omega
    exact False.elim (hw.2.2 (by simpa only [same] using red))

theorem no_four (base T pad : Nat) (hb : 4≤base) :
    NoFour (graph base T pad) := by
  intro v ir ib orr ob ri bi ro bo
  rw [actual_red] at ri ro
  rw [actual_blue] at bi bo
  unfold RedArc at ri ro
  unfold BlueArc at bi bo
  rcases ro with ro|ro|ro|ro|ro|ro
  all_goals rcases bo with bo|bo|bo|bo|bo|⟨i,hi,bo,bo'⟩
  all_goals try (simp only [port,maskStart] at *; omega)
  all_goals
    have e : orr.val=ob.val := by omega
    exact bo.2.2 (by rw [←e]; exact ro.2.2)

theorem restrained (base T pad : Nat) (hb : 4≤base) :
    Restrained (graph base T pad) :=
  ⟨red_out_unique _ _ _ hb,red_in_unique _ _ _ hb,blue_out_unique _ _ _ hb,
    blue_in_unique _ _ _ hb,no_four _ _ _ hb⟩

theorem root_no_in (base T pad : Nat) (hb : 4≤base) (u : Fin (cost base T pad)) (color : Bool) :
    edge (graph base T pad) color u root=false := by
  cases color <;> apply Bool.eq_false_iff.mpr
  · intro h
    have e := (actual_blue u root).mp h
    unfold BlueArc at e
    rcases e with e|e|e|e|e|⟨i,hi,hu,hv⟩ <;> simp only [port,maskStart,maskEntry,Fin.val_mk] at * <;> (try split_ifs at *) <;> omega
  · intro h
    have e := (actual_red u root).mp h
    unfold RedArc at e
    rcases e with e|e|e|e|e|e <;> simp only [maskStart,Fin.val_mk] at * <;> omega

theorem root_no_blue_out (base T pad : Nat) (hb : 4≤base) (v : Fin (cost base T pad)) :
    (graph base T pad).blue root v=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have e := (actual_blue root v).mp h
  unfold BlueArc at e
  rcases e with e|e|e|e|e|⟨i,hi,hu,hv⟩ <;> simp only [port,maskStart,Fin.val_mk] at * <;> omega

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.restrained
#print axioms ILR.G2Jan01.Strict.ClockMask.root_no_in
#print axioms ILR.G2Jan01.Strict.ClockMask.root_no_blue_out

