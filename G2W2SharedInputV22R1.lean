import G2W2SharedGraphV22R3

/-! Real input channels for the signed shared G2 W2 graph. Channel zero
is the only common clock/feeder/mask channel; every non-clock vertex has
its own red singleton channel. Inactive labels over the three clock
vertices have empty inputs and add no real injection edges. -/
namespace ILR.G2W2SharedV22

variable {m : Nat} {D : Spec m}

def channel (D : Spec m) (k : Fin (cost D+1)) : Option (State D) :=
  Fin.cases none (fun i => some (decode D i)) k

def RedStart : Option (State D)→State D→Prop
  | none,v => v=.clock0
  | some h,v => v=h ∧ Private h

def BlueStart : Option (State D)→State D→Prop
  | none,v => (∃ x : Fin D.A, x.val=0 ∧ v=.feed x) ∨
                  (∃ x : Fin (2*D.T), x.val=0 ∧ v=.mask x)
  | some _,_ => False

noncomputable def inputs (D : Spec m) : Inputs (cost D) (cost D+1) := by
  classical
  exact fun k => ⟨fun v => decide (RedStart (channel D k) (decode D v)),
    fun v => decide (BlueStart (channel D k) (decode D v))⟩

theorem input_red (D : Spec m) (k : Fin (cost D+1)) (v : Fin (cost D)) :
    (inputs D k).red v=true ↔ RedStart (channel D k) (decode D v) := by
  simp [inputs]

theorem input_blue (D : Spec m) (k : Fin (cost D+1)) (v : Fin (cost D)) :
    (inputs D k).blue v=true ↔ BlueStart (channel D k) (decode D v) := by
  simp [inputs]

inductive Paths (c : Option (State D)) : Nat→Nat→State D→Prop
  | startRed {u} : RedStart c u→Paths c 1 0 u
  | startBlue {u} : BlueStart c u→Paths c 0 1 u
  | red {i j u v} : Paths c i j u→RedArc u v→Paths c (i+1) j v
  | blue {i j u v} : Paths c i j u→BlueArc u v→Paths c i (j+1) v

private theorem add_state_trail {U : Support (cost D)} {c : Option (State D)} {i j : Nat}
    {a b : Nat} {v : Fin (cost D)} (w : Walk (graph D) U i j v)
    (start : ∀ u, U u=true → Paths c a b (decode D u)) : Paths c (a+i) (b+j) (decode D v) := by
  induction w with
  | start h => simpa only [Nat.add_zero] using start _ h
  | red _ e ih => rw [←Nat.add_assoc]; exact .red ih ((actual_red D _ _).mp e)
  | blue _ e ih => rw [←Nat.add_assoc]; exact .blue ih ((actual_blue D _ _).mp e)

theorem fromInput {k : Fin (cost D+1)} {i j : Nat} {v : Fin (cost D)}
    (p : InputWalk (graph D) (inputs D k) i j v) : Paths (channel D k) i j (decode D v) := by
  cases p with
  | red w =>
    have h := add_state_trail (a:=1) (b:=0) w (fun u hu => Paths.startRed ((input_red D k u).mp hu))
    simpa only [Nat.add_comm 1,Nat.zero_add] using h
  | blue w =>
    have h := add_state_trail (a:=0) (b:=1) w (fun u hu => Paths.startBlue ((input_blue D k u).mp hu))
    simpa only [Nat.add_comm 1,Nat.zero_add] using h

private theorem append_actual_red {k : Fin (cost D+1)} {i j : Nat} {u v : Fin (cost D)}
    (w : InputWalk (graph D) (inputs D k) i j u) (e : (graph D).red u v=true) :
    InputWalk (graph D) (inputs D k) (i+1) j v := by
  cases w with
  | red w => exact .red (.red w e)
  | blue w => exact .blue (.red w e)

private theorem append_actual_blue {k : Fin (cost D+1)} {i j : Nat} {u v : Fin (cost D)}
    (w : InputWalk (graph D) (inputs D k) i j u) (e : (graph D).blue u v=true) :
    InputWalk (graph D) (inputs D k) i (j+1) v := by
  cases w with
  | red w => exact .red (.blue w e)
  | blue w => exact .blue (.blue w e)

theorem toInput {k : Fin (cost D+1)} {i j : Nat} {v : State D}
    (p : Paths (channel D k) i j v) : InputWalk (graph D) (inputs D k) i j (index D v) := by
  induction p with
  | @startRed u e =>
      exact .red (.start ((input_red D k (index D u)).mpr (by simpa only [decode_index] using e)))
  | @startBlue u e =>
      exact .blue (.start ((input_blue D k (index D u)).mpr (by simpa only [decode_index] using e)))
  | red _ e ih =>
      exact append_actual_red ih ((actual_red D _ _).mpr (by simpa only [decode_index] using e))
  | blue _ e ih =>
      exact append_actual_blue ih ((actual_blue D _ _).mpr (by simpa only [decode_index] using e))

theorem input_exact (D : Spec m) (k : Fin (cost D+1)) (i j : Nat) (v : Fin (cost D)) :
    inputSet (graph D) (inputs D k) i j v=true ↔ Paths (channel D k) i j (decode D v) := by
  rw [inputSet_iff_walk]
  constructor
  · exact fromInput
  · intro h
    have e : index D (decode D v)=v := decode_inj D (decode_index D _)
    exact e ▸ toInput h

theorem main_exact (D : Spec m) (i j : Nat) (v : State D) :
    inputSet (graph D) (inputs D 0) i j (index D v)=true ↔ Paths none i j v := by
  simpa only [channel,Fin.cases_zero,decode_index] using input_exact D 0 i j (index D v)

private theorem private_red_closed {u v : State D} (h : Private u) (e : RedArc u v) : Private v := by
  cases u <;> cases v <;> simp_all [Private,RedArc]

private theorem private_blue_closed {u v : State D} (h : Private u) (e : BlueArc u v) : Private v := by
  cases u <;> cases v <;> simp_all [Private,BlueArc]

theorem private_paths_away {s v : State D} {i j : Nat} (p : Paths (some s) i j v) : Private v := by
  induction p with
  | startRed h =>
    obtain ⟨rfl,h⟩ := h
    exact h
  | startBlue h => exact h.elim
  | red _ e ih => exact private_red_closed ih e
  | blue _ e ih => exact private_blue_closed ih e

theorem private_atoms (D : Spec m) (s : State D) (ok : Private s) :
    IsPoint (inputSet (graph D) (inputs D (Fin.succ (index D s))) 1 0) (index D s) := by
  intro v
  change (inputs D (Fin.succ (index D s))).red v=single (index D s) v
  apply Bool.eq_iff_iff.mpr
  rw [input_red]
  simp only [channel,Fin.cases_succ,decode_index,RedStart,ok,and_true,single,decide_eq_true_eq]
  exact ⟨fun e => decode_inj D (e.trans (decode_index D s).symm),
    fun e => (congrArg (decode D) e).trans (decode_index D s)⟩

theorem no_private_target (D : Spec m) (k : Fin (cost D+1)) (hne : k≠0) (i j : Nat) :
    inputSet (graph D) (inputs D k) i j (index D .target)≠true := by
  intro p
  cases k using Fin.cases with
  | zero => exact hne rfl
  | succ u =>
    have path := (input_exact D u.succ i j (index D .target)).mp p
    have h : Paths (some (decode D u)) i j .target := by
      simpa only [channel,Fin.cases_succ,decode_index] using path
    exact private_paths_away h

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.input_exact
#print axioms ILR.G2W2SharedV22.main_exact
#print axioms ILR.G2W2SharedV22.private_atoms
#print axioms ILR.G2W2SharedV22.no_private_target
