import G2W2ExactFirstIndexV29
import G2Jan01PackingOne
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
open scoped BigOperators

variable {m : Nat}

abbrev Dlead (d : Nat) : Nat := d+1

inductive Node (S : Spec m) (d pad : Nat) where
  | clock (v : Fin (2*d))
  | target
  | pre (v : Fin (2*Dlead d))
  | mask (v : Fin 2)
  | feed (v : Fin S.A)
  | petal (k : Fin m) (v : Fin (sizePetal S k))
  | pad (v : Fin pad)

variable {S : Spec m} {d pad : Nat}

abbrev Repr (S : Spec m) (d pad : Nat) :=
  Fin (2*d) ⊕ (Unit ⊕ (Fin (2*Dlead d) ⊕ (Fin 2 ⊕ (Fin S.A ⊕ ((Σ k : Fin m,Fin (sizePetal S k)) ⊕ Fin pad)))))

def Node.toRepr : Node S d pad→Repr S d pad
  | .clock v => .inl v
  | .target => .inr (.inl ())
  | .pre v => .inr (.inr (.inl v))
  | .mask v => .inr (.inr (.inr (.inl v)))
  | .feed v => .inr (.inr (.inr (.inr (.inl v))))
  | .petal k v => .inr (.inr (.inr (.inr (.inr (.inl ⟨k,v⟩)))))
  | .pad v => .inr (.inr (.inr (.inr (.inr (.inr v)))))

def Node.ofRepr : Repr S d pad→Node S d pad
  | .inl v => .clock v
  | .inr (.inl ()) => .target
  | .inr (.inr (.inl v)) => .pre v
  | .inr (.inr (.inr (.inl v))) => .mask v
  | .inr (.inr (.inr (.inr (.inl v)))) => .feed v
  | .inr (.inr (.inr (.inr (.inr (.inl ⟨k,v⟩))))) => .petal k v
  | .inr (.inr (.inr (.inr (.inr (.inr v))))) => .pad v

def Node.reprEquiv : Node S d pad ≃ Repr S d pad :=
  ⟨Node.toRepr,Node.ofRepr,by intro x; cases x <;> rfl,
    by intro x; rcases x with v|(v|v|(v|v|(⟨k,v⟩|v))) <;> rfl⟩

instance : Fintype (Node S d pad) :=
  Fintype.ofEquiv (Repr S d pad) Node.reprEquiv.symm

def cost (S : Spec m) (d pad : Nat) : Nat :=
  2*d+1+2*Dlead d+2+S.A+(∑ k : Fin m,sizePetal S k)+pad

theorem card_node (S : Spec m) (d pad : Nat) : Fintype.card (Node S d pad)=cost S d pad := by
  rw [Fintype.card_congr (@Node.reprEquiv _ S d pad)]
  simp [Repr,cost]
  omega

noncomputable def nodeEquiv (S : Spec m) (d pad : Nat) : Node S d pad ≃ Fin (cost S d pad) :=
  (Fintype.equivFin (Node S d pad)).trans ⟨Fin.cast (card_node S d pad),Fin.cast (card_node S d pad).symm,by intro v; apply Fin.ext; rfl,by intro v; apply Fin.ext; rfl⟩

noncomputable def encode (v : Node S d pad) : Fin (cost S d pad) := nodeEquiv S d pad v
noncomputable def decode (v : Fin (cost S d pad)) : Node S d pad := (nodeEquiv S d pad).symm v

@[simp] theorem decode_encode (v : Node S d pad) : decode (encode v)=v := (nodeEquiv S d pad).symm_apply_apply v
@[simp] theorem encode_decode (v : Fin (cost S d pad)) : encode (decode v)=v := (nodeEquiv S d pad).apply_symm_apply v

def RedArc : Node S d pad→Node S d pad→Prop
  | .clock v,.clock w => v.val<d ∧ w.val=v.val+1
  | .pre v,.pre w => Dlead d≤v.val+1 ∧ w.val=v.val+1
  | .mask v,.mask w => v.val=0 ∧ w.val=1
  | .feed v,.feed w => w.val=v.val+1
  | .feed x,.petal k v => Jump S k x v
  | .petal k u,z => ∃ v : Fin (sizePetal S k), z=.petal k v ∧ (graphPetal S k).red u v=true
  | _,_ => False

def BlueArc : Node S d pad→Node S d pad→Prop
  | .clock v,.clock w => d≤v.val ∧
      ((v.val+1<2*d ∧ w.val=v.val+1) ∨ (v.val+1=2*d ∧ w.val=0))
  | .clock v,.target => v.val=0
  | .pre v,.pre w => v.val+1<Dlead d ∧ w.val=v.val+1
  | .pre v,.feed x => v.val+1=2*Dlead d ∧ x.val=0
  | .petal k u,z => ∃ v : Fin (sizePetal S k), z=.petal k v ∧ (graphPetal S k).blue u v=true
  | _,_ => False

def Private : Node S d pad→Prop
  | .clock _ | .target => False
  | _ => True

def RedStart : Option (Node S d pad)→Node S d pad→Prop
  | none,.clock v => v.val=0
  | none,_ => False
  | some u,v => v=u ∧ Private u

def BlueStart : Option (Node S d pad)→Node S d pad→Prop
  | none,.pre v => v.val=0
  | none,.mask v => v.val=0
  | _,_ => False

noncomputable def graph (S : Spec m) (d pad : Nat) : ILR.Graph (cost S d pad) := by
  classical exact ⟨fun u v => decide (RedArc (decode u) (decode v)),fun u v=>decide (BlueArc (decode u) (decode v))⟩

theorem actual_red (u v : Fin (cost S d pad)) :
    (graph S d pad).red u v=true ↔ RedArc (decode u) (decode v) := by classical simp [graph]
theorem actual_blue (u v : Fin (cost S d pad)) :
    (graph S d pad).blue u v=true ↔ BlueArc (decode u) (decode v) := by classical simp [graph]

noncomputable def channel (k : Fin (cost S d pad+1)) : Option (Node S d pad) :=
  Fin.cases none (fun u => some (decode u)) k

noncomputable def inputs (S : Spec m) (d pad : Nat) :
    Inputs (cost S d pad) (cost S d pad+1) := by
  classical exact fun k=>⟨fun v=>decide (RedStart (channel k) (decode v)),fun v=>decide (BlueStart (channel k) (decode v))⟩

theorem input_red (k : Fin (cost S d pad+1)) (v : Fin (cost S d pad)) :
    (inputs S d pad k).red v=true ↔ RedStart (channel k) (decode v) := by classical simp [inputs]
theorem input_blue (k : Fin (cost S d pad+1)) (v : Fin (cost S d pad)) :
    (inputs S d pad k).blue v=true ↔ BlueStart (channel k) (decode v) := by classical simp [inputs]

inductive Path (c : Option (Node S d pad)) : Nat→Nat→Node S d pad→Prop
  | startRed {v} : RedStart c v→Path c 1 0 v
  | startBlue {v} : BlueStart c v→Path c 0 1 v
  | red {i j u v} : Path c i j u→RedArc u v→Path c (i+1) j v
  | blue {i j u v} : Path c i j u→BlueArc u v→Path c i (j+1) v

theorem extend_walk {U : Support (cost S d pad)} {c : Option (Node S d pad)} {i j a b : Nat}
    {v : Fin (cost S d pad)} (h : Walk (graph S d pad) U i j v)
    (start : ∀ u, U u=true→Path c a b (decode u)) : Path c (a+i) (b+j) (decode v) := by
  induction h with
  | start h => simpa using start _ h
  | red _ e ih => rw [←Nat.add_assoc]; exact .red ih (actual_red _ _ |>.mp e)
  | blue _ e ih => rw [←Nat.add_assoc]; exact .blue ih (actual_blue _ _ |>.mp e)

theorem input_path_exact (k : Fin (cost S d pad+1)) (i j : Nat) (v : Fin (cost S d pad)) :
    inputSet (graph S d pad) (inputs S d pad k) i j v=true ↔ Path (channel k) i j (decode v) := by
  rw [inputSet_iff_walk]
  constructor
  · intro p
    cases p with
    | red h =>
      have e := extend_walk (a := 1) (b := 0) h (fun u hu=>Path.startRed ((input_red k u).mp hu))
      simpa [Nat.add_comm] using e
    | blue h =>
      have e := extend_walk (a := 0) (b := 1) h (fun u hu=>Path.startBlue ((input_blue k u).mp hu))
      simpa [Nat.add_comm] using e
  · intro h
    have hh : ∀ a b v, Path (channel k) a b v → InputWalk (graph S d pad) (inputs S d pad k) a b (encode v) := by
      intro a b v path
      induction path with
      | startRed e => exact .red (.start ((input_red k _).mpr (by simpa using e)))
      | startBlue e => exact .blue (.start ((input_blue k _).mpr (by simpa using e)))
      | @red a b u v _ e ih =>
        have arc := (actual_red (encode u) (encode v)).mpr (by simpa using e)
        cases ih with
        | red q => exact .red (.red q arc)
        | blue q => exact .blue (.red q arc)
      | @blue a b u v _ e ih =>
        have arc := (actual_blue (encode u) (encode v)).mpr (by simpa using e)
        cases ih with
        | red q => exact .red (.blue q arc)
        | blue q => exact .blue (.blue q arc)
    simpa using hh i j (decode v) h

theorem main_exact (i j : Nat) (v : Node S d pad) :
    inputSet (graph S d pad) (inputs S d pad 0) i j (encode v)=true ↔ Path none i j v := by
  simpa [channel] using input_path_exact (0:Fin (cost S d pad+1)) i j (encode v)

theorem private_red_closed {u v : Node S d pad} (h : Private u) (arc : RedArc u v) : Private v := by
  cases u <;> cases v <;> simp_all [Private,RedArc]

theorem private_blue_closed {u v : Node S d pad} (h : Private u) (arc : BlueArc u v) : Private v := by
  cases u <;> cases v <;> simp_all [Private,BlueArc]

theorem private_path {s v : Node S d pad} {i j : Nat} (p : Path (some s) i j v) : Private v := by
  induction p with
  | startRed e => obtain ⟨rfl,e⟩ := e; exact e
  | startBlue e => cases v <;> contradiction
  | red _ e ih => exact private_red_closed ih e
  | blue _ e ih => exact private_blue_closed ih e

theorem no_private_main {k : Fin (cost S d pad+1)} (ne : k≠0) (i j : Nat) (v : Node S d pad)
    (notPrivate : ¬Private v) : inputSet (graph S d pad) (inputs S d pad k) i j (encode v)≠true := by
  intro e
  have p := (input_path_exact k i j (encode v)).mp e
  rw [decode_encode] at p
  rcases Fin.eq_zero_or_eq_succ k with h|⟨z,h⟩
  · exact ne h
  · subst k
    unfold channel at p
    exact notPrivate (private_path (by simpa using p))

theorem private_atom (v : Node S d pad) (hv : Private v) :
    IsPoint (inputSet (graph S d pad) (inputs S d pad (encode v).succ) 1 0) (encode v) := by
  intro w
  change (inputs S d pad (encode v).succ).red w=single (encode v) w
  apply Bool.eq_iff_iff.mpr
  rw [input_red]
  simp [channel,RedStart,hv,single]
  constructor
  · intro e
    have h := congrArg encode e
    simpa using h
  · intro e
    rw [e,decode_encode]

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.card_node
#print axioms ILR.G2Jan01.LongClock.input_path_exact
#print axioms ILR.G2Jan01.LongClock.no_private_main
#print axioms ILR.G2Jan01.LongClock.private_atom

