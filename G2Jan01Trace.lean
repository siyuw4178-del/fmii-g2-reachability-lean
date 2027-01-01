import ILR.GraphLemmas

/-!
Every trace is a physical walk of the existing two-color Boolean FM-II graph.
Its list records one colored edge and its destination, not another graph model.
Input edges are represented separately and cannot be removed as cycles.
-/
namespace ILR.G2Jan01

abbrev Step (n : Nat) := Bool × Fin n
def edge (G : Graph n) (isRed : Bool) (x y : Fin n) : Bool :=
  if isRed then G.red x y else G.blue x y

inductive Trace (G : Graph n) : Fin n → List (Step n) → Fin n → Prop where
  | nil (v : Fin n) : Trace G v [] v
  | cons {u v w : Fin n} {c : Bool} {p : List (Step n)} :
      edge G c u v = true → Trace G v p w → Trace G u ((c,v)::p) w

def vertices (p : List (Step n)) : List (Fin n) := p.map Prod.snd

def redCount : List (Step n) → Nat
  | [] => 0
  | x::xs => (if x.1 then 1 else 0) + redCount xs

def blueCount : List (Step n) → Nat
  | [] => 0
  | x::xs => (if x.1 then 0 else 1) + blueCount xs

@[simp] theorem vertices_append (xs ys : List (Step n)) :
    vertices (xs ++ ys) = vertices xs ++ vertices ys := List.map_append

@[simp] theorem vertices_length (xs : List (Step n)) : (vertices xs).length = xs.length := by
  simp [vertices]

@[simp] theorem redCount_append (xs ys : List (Step n)) :
    redCount (xs ++ ys) = redCount xs + redCount ys := by
  induction xs with
  | nil => simp [redCount]
  | cons x xs ih => simp [redCount, ih, Nat.add_assoc]

@[simp] theorem blueCount_append (xs ys : List (Step n)) :
    blueCount (xs ++ ys) = blueCount xs + blueCount ys := by
  induction xs with
  | nil => simp [blueCount]
  | cons x xs ih => simp [blueCount, ih, Nat.add_assoc]

theorem counts_length (xs : List (Step n)) : redCount xs + blueCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c,v⟩
    cases c <;> simp [redCount, blueCount] <;> omega

theorem Trace.append {G : Graph n} {u v w : Fin n} {p q : List (Step n)}
    (left : Trace G u p v) (right : Trace G v q w) : Trace G u (p ++ q) w := by
  induction left with
  | nil _ => exact right
  | cons h _ ih => exact Trace.cons h (ih right)

theorem Trace.split_at_destination {G : Graph n} {u w x : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (hx : x ∈ vertices p) :
    ∃ a b, p = a ++ b ∧ 0 < a.length ∧ Trace G u a x ∧ Trace G x b w := by
  induction h with
  | nil v => simp [vertices] at hx
  | @cons u v w c p he tail ih =>
    change x ∈ v :: vertices p at hx
    rcases List.mem_cons.mp hx with same | mem
    · subst x
      exact ⟨[(c,v)],p,rfl,by simp,Trace.cons he (Trace.nil _),tail⟩
    · obtain ⟨a,b,eq,ap,ha,hb⟩ := ih mem
      exact ⟨(c,v)::a,b,by simp [eq],by simp,Trace.cons he ha,hb⟩

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (h : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    have ays : a ∈ ys := sub (by simp)
    have sub' : as ⊆ ys.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne ne).2 (sub (List.mem_cons_of_mem a hx))
    have le := ih (ys.erase a) ht sub'
    have count := List.length_erase_of_mem ays
    have pos : 0 < ys.length := List.length_pos_of_mem ays
    simp only [List.length_cons]
    omega

theorem nodup_length_le_fin {xs : List (Fin n)} (h : xs.Nodup) : xs.length ≤ n := by
  have hs : xs ⊆ List.finRange n := by
    intro a _
    simp [List.finRange]
  simpa using nodup_length_le_of_subset xs (List.finRange n) h hs

/-- All visited cycle vertices appear in the destination list exactly once.
This includes a possible one-edge self-loop. -/
def SimpleCycle (G : Graph n) (u : Fin n) (p : List (Step n)) : Prop :=
  0 < p.length ∧ Trace G u p u ∧ (vertices p).Nodup

theorem SimpleCycle.length_le {G : Graph n} {u : Fin n} {p : List (Step n)}
    (c : SimpleCycle G u p) : p.length ≤ n := by
  simpa using nodup_length_le_fin c.2.2

/-- The exact cycle-packing-at-most-one condition on the real, colored state graph. -/
def PackingAtMostOne (G : Graph n) : Prop :=
  ∀ u v : Fin n, ∀ p q : List (Step n), SimpleCycle G u p → SimpleCycle G v q →
    ∃ x : Fin n, x ∈ vertices p ∧ x ∈ vertices q

/-- Extract a contiguous simple directed cycle and preserve both physical
prefix and suffix at its common root. -/
theorem Trace.extract_simple_cycle {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (hnd : ¬(u :: vertices p).Nodup) :
    ∃ a c b x, p = a ++ c ++ b ∧ Trace G u a x ∧
      SimpleCycle G x c ∧ Trace G x b w := by
  induction h with
  | nil v => simp [vertices] at hnd
  | @cons u v w color p he tail ih =>
    have notdup : ¬ (u :: v :: vertices p).Nodup := hnd
    by_cases later : (v :: vertices p).Nodup
    · have umem : u ∈ v :: vertices p := by
        by_cases mem : u ∈ v :: vertices p
        · exact mem
        · exact False.elim (notdup (List.nodup_cons.mpr ⟨mem,later⟩))
      rcases List.mem_cons.mp umem with same | hmem
      · subst v
        exact ⟨[],[(color,u)],p,u,rfl,Trace.nil _,⟨by simp,Trace.cons he (Trace.nil _),by simp [vertices]⟩,tail⟩
      · obtain ⟨q,r,eq,qp,hq,hr⟩ := tail.split_at_destination hmem
        refine ⟨[],(color,v)::q,r,u,by simp [eq],Trace.nil _,
          ⟨by simp,Trace.cons he hq,?_⟩,hr⟩
        have lsub : List.Sublist (v :: vertices q) (v :: vertices p) := by
          rw [eq,vertices_append]
          exact List.Sublist.cons₂ _ (List.sublist_append_left _ _)
        exact List.Nodup.sublist lsub later
    · obtain ⟨a,c,b,x,eq,ha,hc,hb⟩ := ih later
      exact ⟨(color,v)::a,c,b,x,by simp [eq],Trace.cons he ha,hc,hb⟩

/-- An input-inclusive walk of length above n has at least n state-edges
and a simple directed cycle among its actual visited vertices. -/
theorem Trace.extract_of_length {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (large : n ≤ p.length) :
    ∃ a c b x, p = a ++ c ++ b ∧ Trace G u a x ∧
      SimpleCycle G x c ∧ Trace G x b w := by
  apply h.extract_simple_cycle
  intro hn
  have hp := nodup_length_le_fin hn
  simp only [List.length_cons,vertices_length] at hp
  omega

/-- A walk at the reduced counts can receive any removed cycle, because
its own simple cycle intersects that removed simple cycle. -/
theorem Trace.insert_cycle {G : Graph n} {u w x : Fin n} {p c : List (Step n)}
    (pack : PackingAtMostOne G) (h : Trace G u p w) (large : n ≤ p.length)
    (hc : SimpleCycle G x c) :
    ∃ p', Trace G u p' w ∧ redCount p' = redCount p + redCount c ∧
      blueCount p' = blueCount p + blueCount c := by
  obtain ⟨a,d,b,y,eq,_,hd,_⟩ := h.extract_of_length large
  obtain ⟨z, memC, memD⟩ := pack x y c d hc hd
  have memP : z ∈ vertices p := by
    rw [eq,vertices_append,vertices_append]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr memD)))
  obtain ⟨pref,suff,eqP,_,hp,hs⟩ := h.split_at_destination memP
  obtain ⟨cl,cr,eqC,_,hl,hr⟩ := hc.2.1.split_at_destination memC
  let p' := pref ++ (cr ++ cl) ++ suff
  refine ⟨p', (hp.append (hr.append hl)).append hs, ?_, ?_⟩
  · simp only [p',redCount_append,eqP,eqC]
    omega
  · simp only [p',blueCount_append,eqP,eqC]
    omega


/-- Traces include their physical first state; an input may land on the
removed cycle, so this membership case cannot be silently discarded. -/
theorem Trace.split_at_vertex {G : Graph n} {u w x : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (hx : x ∈ u :: vertices p) :
    ∃ a b, p = a ++ b ∧ Trace G u a x ∧ Trace G x b w := by
  rcases List.mem_cons.mp hx with same | hm
  · subst x
    exact ⟨[],p,rfl,Trace.nil _,h⟩
  · obtain ⟨a,b,e,_,ha,hb⟩ := h.split_at_destination hm
    exact ⟨a,b,e,ha,hb⟩

private theorem nodup_append_disjoint {α : Type} (as bs : List α)
    (na : as.Nodup) (nb : bs.Nodup) (hd : ∀ z, z ∈ as → z ∉ bs) :
    (as ++ bs).Nodup := by
  induction as with
  | nil => exact nb
  | cons a as ih =>
    obtain ⟨hn,nt⟩ := List.nodup_cons.mp na
    apply List.nodup_cons.mpr
    refine ⟨?_, ih nt (fun z hz => hd z (List.mem_cons_of_mem _ hz))⟩
    intro ha
    rcases List.mem_append.mp ha with p | q
    · exact hn p
    · exact hd a (by simp) q

/-- The sharper complementary-capacity argument. If the shortened walk plus
the removed cycle uses more than n positions, it meets that cycle: otherwise
it avoids a set of c.length vertices and is forced to be simple (a disjoint
cycle would violate the same genuine graph's packing hypothesis). -/
theorem Trace.meets_cycle_of_sum {G : Graph n} {u w x : Fin n} {p c : List (Step n)}
    (pack : PackingAtMostOne G) (h : Trace G u p w) (large : n < c.length + (p.length+1))
    (hc : SimpleCycle G x c) :
    ∃ z : Fin n, z ∈ vertices c ∧ z ∈ u :: vertices p := by
  by_cases nd : (u :: vertices p).Nodup
  · apply Classical.byContradiction
    intro no
    have disj : ∀ z, z ∈ vertices c → z ∉ u :: vertices p :=
      fun z hz hq => no ⟨z,hz,hq⟩
    have hh := nodup_length_le_fin (nodup_append_disjoint _ _ hc.2.2 nd disj)
    simp only [List.length_append,List.length_cons,vertices_length] at hh
    omega
  · obtain ⟨a,d,b,y,eq,_,hd,_⟩ := h.extract_simple_cycle nd
    obtain ⟨z,hz,hzd⟩ := pack x y c d hc hd
    refine ⟨z,hz,List.mem_cons_of_mem _ ?_⟩
    rw [eq,vertices_append,vertices_append]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hzd)))

/-- Splice a rotated true cycle into the shortened competitor or witness.
The input head, endpoint and both color counts are explicitly tracked. -/
theorem Trace.insert_cycle_of_sum {G : Graph n} {u w x : Fin n} {p c : List (Step n)}
    (pack : PackingAtMostOne G) (h : Trace G u p w) (large : n < c.length + (p.length+1))
    (hc : SimpleCycle G x c) :
    ∃ p', Trace G u p' w ∧ redCount p' = redCount p + redCount c ∧
      blueCount p' = blueCount p + blueCount c := by
  obtain ⟨z, memC, memP⟩ := h.meets_cycle_of_sum pack large hc
  obtain ⟨pref,suff,eqP,hp,hs⟩ := h.split_at_vertex memP
  obtain ⟨cl,cr,eqC,_,hl,hr⟩ := hc.2.1.split_at_destination memC
  let p' := pref ++ (cr ++ cl) ++ suff
  refine ⟨p', (hp.append (hr.append hl)).append hs, ?_, ?_⟩
  · simp only [p',redCount_append,eqP,eqC]
    omega
  · simp only [p',blueCount_append,eqP,eqC]
    omega

end ILR.G2Jan01

#print axioms ILR.G2Jan01.nodup_length_le_fin
#print axioms ILR.G2Jan01.SimpleCycle.length_le
#print axioms ILR.G2Jan01.Trace.split_at_destination
#print axioms ILR.G2Jan01.Trace.extract_simple_cycle
#print axioms ILR.G2Jan01.Trace.extract_of_length
#print axioms ILR.G2Jan01.Trace.insert_cycle

#print axioms ILR.G2Jan01.Trace.meets_cycle_of_sum
#print axioms ILR.G2Jan01.Trace.insert_cycle_of_sum
