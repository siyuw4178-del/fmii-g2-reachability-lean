import G2Jan01LongClockThreshold
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
open ILR.G2Jan01
variable {m : Nat} {S : Spec m} {d pad : Nat}

def level : Node S d pad→Nat
  | .clock _ => 0
  | .target => 1
  | .pre _ => 2
  | .feed _ => 3
  | .petal k _ => 4+k.val
  | .mask _ => 4+m
  | .pad _ => 5+m

def depth : Node S d pad→Nat
  | .clock v | .pre v | .feed v | .mask v | .pad v => v.val
  | .target => 0
  | .petal _ v => v.val

def Marked : Node S d pad→Prop
  | .clock v => v.val=0
  | .petal _ v => v.val=0
  | _ => False

/-- All original inter-block edges increase the block level; within a
clock/petal block, exactly the chosen basepoints can reset depth. -/
theorem old_red_progress {a b r : Nat} {u v : Fin (G2W2ActualBouquetV21.cost a b r)}
    (h : (G2W2ActualBouquetV21.graph a b r).red u v=true) : u.val<v.val := by
  open ILR.G2W2ActualBouquetV21 in
  rw [←G2W2ActualBouquetV21.encode_decode u,←G2W2ActualBouquetV21.encode_decode v] at h ⊢
  rw [G2W2ActualBouquetV21.actual_red] at h
  generalize G2W2ActualBouquetV21.decode u=x at *
  generalize G2W2ActualBouquetV21.decode v=y at *
  cases x <;> cases y <;> simp [G2W2ActualBouquetV21.RedArc,G2W2ActualBouquetV21.encode] at h ⊢ <;> omega

theorem old_blue_progress {a b r : Nat} {u v : Fin (G2W2ActualBouquetV21.cost a b r)}
    (hv : v.val≠0) (h : (G2W2ActualBouquetV21.graph a b r).blue u v=true) : u.val<v.val := by
  rw [←G2W2ActualBouquetV21.encode_decode u,←G2W2ActualBouquetV21.encode_decode v] at h ⊢
  rw [←G2W2ActualBouquetV21.encode_decode v] at hv
  rw [G2W2ActualBouquetV21.actual_blue] at h
  generalize G2W2ActualBouquetV21.decode u=x at *
  generalize G2W2ActualBouquetV21.decode v=y at *
  cases x <;> cases y <;> simp [G2W2ActualBouquetV21.BlueArc,G2W2ActualBouquetV21.encode] at h hv ⊢ <;> omega

theorem red_level {u v : Node S d pad} (arc : RedArc u v) : level u≤level v := by
  cases u <;> cases v <;> simp [RedArc,level] at arc ⊢ <;> omega
theorem blue_level {u v : Node S d pad} (arc : BlueArc u v) : level u≤level v := by
  cases u <;> cases v <;> simp [BlueArc,level] at arc ⊢ <;> omega

def Earlier (u v : Node S d pad) : Prop := level u<level v ∨ (level u=level v ∧ depth u<depth v)

theorem earlier_trans {u v w : Node S d pad} (h : Earlier u v) (g : Earlier v w) : Earlier u w := by
  unfold Earlier at *
  omega

theorem red_earlier {u v : Node S d pad} (arc : RedArc u v) : Earlier u v := by
  cases u <;> cases v <;> simp [RedArc,Earlier,level,depth] at arc ⊢
  all_goals try omega
  rename_i k x l y
  obtain ⟨z,ez,e⟩ := arc
  have hk : l=k := by cases ez; assumption
  subst l
  have he : y=z := by cases ez; exact eq_of_heq (by assumption : HEq y z)
  subst y
  exact Or.inr ⟨rfl,old_red_progress e⟩

theorem blue_earlier {u v : Node S d pad} (notMarked : ¬Marked v) (arc : BlueArc u v) :
    Earlier u v := by
  cases u <;> cases v <;> simp [BlueArc,Earlier,level,depth,Marked] at arc notMarked ⊢
  all_goals try omega
  rename_i k x l y
  obtain ⟨z,ez,e⟩ := arc
  have hk : l=k := by cases ez; assumption
  subst l
  have he : y=z := by cases ez; exact eq_of_heq (by assumption : HEq y z)
  subst y
  exact Or.inr ⟨rfl,old_blue_progress notMarked e⟩

def rootPetal (k : Fin m) : Fin (sizePetal S k) :=
  G2W2ActualBouquetV21.encode (.root : G2W2ActualBouquetV21.Vertex (S.a k) (S.b k) (S.r k))

noncomputable def mark (dp : 0<d) : Fin (m+1)→Fin (cost S d pad) :=
  Fin.cases (encode (zeroClock dp)) (fun k => encode (.petal k (rootPetal k)))

noncomputable def marks (S : Spec m) (d pad : Nat) (dp : 0<d) : Finset (Fin (cost S d pad)) :=
  Finset.univ.image (mark dp)

theorem mark_injective (dp : 0<d) : Function.Injective (mark (S:=S) (pad:=pad) dp) := by
  intro i j eq
  have h := congrArg decode eq
  rcases Fin.eq_zero_or_eq_succ i with e|⟨i,e⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with f|⟨j,f⟩
  · rw [e,f]
  · rw [e,f] at h
    simp [mark,zeroClock] at h
  · rw [e,f] at h
    simp [mark,zeroClock] at h
  · rw [e,f] at h ⊢
    simp [mark] at h
    exact congrArg Fin.succ h.1

theorem marks_card (dp : 0<d) : (marks S d pad dp).card=m+1 := by
  unfold marks
  rw [Finset.card_image_of_injective _ (mark_injective dp)]
  simp

theorem marked_iff_mem (dp : 0<d) (v : Fin (cost S d pad)) :
    Marked (decode v) ↔ v∈marks S d pad dp := by
  classical
  constructor
  · intro h
    unfold marks
    apply Finset.mem_image.mpr
    cases he : decode v with
    | clock u =>
      have e : u.val=0 := by simpa [he,Marked] using h
      refine ⟨0,by simp,?_⟩
      have h' : decode v=zeroClock dp := by
        rw [he]
        exact congrArg Node.clock (Fin.ext e)
      simpa [mark] using congrArg encode h'.symm
    | petal k u =>
      have e : u.val=0 := by simpa [he,Marked] using h
      have h' : decode v=.petal k (rootPetal k) := by
        rw [he]
        exact congrArg (Node.petal k) (Fin.ext e)
      exact ⟨k.succ,by simp,by simpa [mark] using congrArg encode h'.symm⟩
    | _ => simp [he,Marked] at h
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rw [←hi]
    rcases Fin.eq_zero_or_eq_succ i with e|⟨j,e⟩
    · rw [e]; simp [mark,zeroClock,Marked]
    · rw [e]; simp [mark,rootPetal,Marked,G2W2ActualBouquetV21.encode]

theorem edge_level {u v : Fin (cost S d pad)} {c : Bool}
    (h : edge (graph S d pad) c u v=true) :
    level (decode u)≤level (decode v) := by
  cases c
  · exact blue_level ((actual_blue _ _).mp h)
  · exact red_level ((actual_red _ _).mp h)

theorem edge_earlier {u v : Fin (cost S d pad)} {c : Bool}
    (h : edge (graph S d pad) c u v=true) (hm : ¬Marked (decode v)) :
    Earlier (decode u) (decode v) := by
  cases c
  · exact blue_earlier hm ((actual_blue _ _).mp h)
  · exact red_earlier ((actual_red _ _).mp h)

theorem trace_level {u v : Fin (cost S d pad)} {p : List (Step (cost S d pad))}
    (t : Trace (graph S d pad) u p v) : level (decode u)≤level (decode v) := by
  induction t with
  | nil => rfl
  | cons h _ ih => exact Nat.le_trans (edge_level h) ih

theorem trace_earlier {u v : Fin (cost S d pad)} {p : List (Step (cost S d pad))}
    (t : Trace (graph S d pad) u p v) (pos : 0<p.length)
    (avoid : ∀ z∈vertices p,¬Marked (decode z)) : Earlier (decode u) (decode v) := by
  induction t with
  | nil => simp at pos
  | @cons u w v c p h ht ih =>
    have now := edge_earlier h (avoid w (by simp [vertices]))
    by_cases empty : p=[]
    · subst p
      cases ht
      exact now
    · have len : 0<p.length := List.length_pos_iff.mpr empty
      exact earlier_trans now (ih len (fun z hz => avoid z (List.mem_cons_of_mem _ hz)))

def Feedback (G : Graph n) (H : Finset (Fin n)) : Prop :=
  ∀ u p, SimpleCycle G u p→∃ v, v∈H ∧ v∈vertices p

theorem marks_feedback (dp : 0<d) : Feedback (graph S d pad) (marks S d pad dp) := by
  intro u p cy
  by_contra! h
  have no : ∀ z∈vertices p,¬Marked (decode z) :=
    fun z hz hm => h z ((marked_iff_mem dp z).mp hm) hz
  have bad := trace_earlier cy.2.1 cy.1 no
  unfold Earlier at bad
  omega

structure Cycle (G : Graph n) where
  start : Fin n
  steps : List (Step n)
  simple : SimpleCycle G start steps

def Packing (G : Graph n) (k : Nat) : Prop :=
  ∃ f : Fin k→Cycle G, ∀ i j, i≠j→∀ v∈vertices (f i).steps, v∉vertices (f j).steps

theorem packed_upper (dp : 0<d) {k : Nat} (h : Packing (graph S d pad) k) : k≤m+1 := by
  classical
  obtain ⟨f,disj⟩ := h
  have each (i : Fin k) := marks_feedback (S:=S) (pad:=pad) dp (f i).start (f i).steps (f i).simple
  let g (i : Fin k) : ↥(marks S d pad dp) := ⟨Classical.choose (each i),(Classical.choose_spec (each i)).1⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have hi : (g i).val∈vertices (f i).steps := (Classical.choose_spec (each i)).2
    have hj : (g i).val∈vertices (f j).steps := by rw [eq]; exact (Classical.choose_spec (each j)).2
    exact disj i j ne _ hi hj
  have le := Fintype.card_le_of_injective g inj
  simpa [Fintype.card_coe,marks_card] using le

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.marked_iff_mem
#print axioms ILR.G2Jan01.LongClock.marks_feedback
#print axioms ILR.G2Jan01.LongClock.packed_upper

