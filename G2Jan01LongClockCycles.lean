import G2Jan01LongClockFeedback

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
open ILR.G2Jan01
variable {m : Nat} {S : Spec m} {d pad : Nat}

theorem visited_level_between {u w : Fin (cost S d pad)} {p : List (Step (cost S d pad))}
    (t : Trace (graph S d pad) u p w) (z : Fin (cost S d pad)) (hz : z∈u::vertices p) :
    level (decode u)≤level (decode z) ∧ level (decode z)≤level (decode w) := by
  obtain ⟨l,r,_,hl,hr⟩ := t.split_at_vertex hz
  exact ⟨trace_level hl,trace_level hr⟩

theorem endpoint_in_trace {G : Graph n} {u w : Fin n} {p : List (Step n)} (t : Trace G u p w) :
    w∈u::vertices p := by
  induction t with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem end_mem_nonempty {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (t : Trace G u p w) (pos : 0<p.length) : w∈vertices p := by
  cases t with
  | nil => simp at pos
  | cons _ tail => exact endpoint_in_trace tail

theorem closed_extract_level {u : Fin (cost S d pad)} {p : List (Step (cost S d pad))}
    (t : Trace (graph S d pad) u p u) (pos : 0<p.length) :
    ∃ C : Cycle (graph S d pad), ∀ z∈vertices C.steps,level (decode z)=level (decode u) := by
  have nd : ¬(u::vertices p).Nodup := fun h => (List.nodup_cons.mp h).1 (end_mem_nonempty t pos)
  obtain ⟨a,c,b,x,e,ha,hc,hb⟩ := t.extract_simple_cycle nd
  refine ⟨⟨x,c,hc⟩,?_⟩
  intro z hz
  have hz' : z∈u::vertices p := by
    rw [e,vertices_append,vertices_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hz))
  have h := visited_level_between t z hz'
  omega

/-- The long clock contains the original fully paid R^d B^d cycle,
recovered from the physical trace rather than just an asserted period. -/
theorem clock_closed_trace (dp : 0<d) :
    ∃ p : List (Step (cost S d pad)),
      Trace (graph S d pad) (encode (zeroClock dp)) p (encode (zeroClock dp)) ∧ 0<p.length := by
  let z : Node S d pad := zeroClock dp
  have hp := clock_laps (S:=S) (pad:=pad) dp 1
  have hit := (main_exact (S:=S) (d:=d) (pad:=pad) (1+d*1) (d*1) z).mpr hp
  obtain ⟨c,u,p,hentry,tr,hr,hb⟩ := (inputSet_iff_physical_trace _ _ _ _ _).mp hit
  have levelU := trace_level tr
  rw [decode_encode] at levelU
  change level (decode u)≤0 at levelU
  have eU : decode u = z := by
    cases hU : decode u with
    | clock v =>
      cases c with
      | false =>
        have bb := (input_blue (0:Fin (cost S d pad+1)) u).mp (by simpa [entry] using hentry)
        simp [channel,hU,BlueStart] at bb
      | true =>
        have rr := (input_red (0:Fin (cost S d pad+1)) u).mp (by simpa [entry] using hentry)
        simp [channel,hU,RedStart] at rr
        exact congrArg Node.clock (Fin.ext rr)
    | target => simp [hU,level] at levelU
    | pre v => simp [hU,level] at levelU
    | mask v => simp [hU,level] at levelU
    | feed v => simp [hU,level] at levelU
    | petal k v => simp [hU,level] at levelU
    | pad v => simp [hU,level] at levelU
  have eu : u=encode z := by
    have e := congrArg encode eU
    simpa using e
  rw [eu] at tr
  have cnt := total_counts_length c p
  rw [hr,hb] at cnt
  exact ⟨p,tr,by omega⟩

/-- Lift the actual historical bouquet trails, without changing any
physical color edge or their counts, to the new long-clock graph. -/
theorem lift_petal_walk (k : Fin m) {u v : G2W2ActualBouquetV21.Vertex (S.a k) (S.b k) (S.r k)}
    {i j : Nat} (h : G2W2ActualBouquetV21.Trail u i j v) :
    Walk (graph S d pad) (single (encode (.petal k (G2W2ActualBouquetV21.encode u)))) i j
      (encode (.petal k (G2W2ActualBouquetV21.encode v))) := by
  induction h with
  | init => exact .start (by simp [single])
  | @red i j u v _ e ih =>
    have ee := (G2W2ActualBouquetV21.actual_red u v).mpr e
    exact .red ih ((actual_red _ _).2 (by
      rw [decode_encode,decode_encode]
      exact ⟨_,rfl,ee⟩))
  | @blue i j u v _ e ih =>
    have ee := (G2W2ActualBouquetV21.actual_blue u v).mpr e
    exact .blue ih ((actual_blue _ _).2 (by
      rw [decode_encode,decode_encode]
      exact ⟨_,rfl,ee⟩))

theorem petal_closed_trace (k : Fin m) (ha : 0<S.a k) :
    ∃ p : List (Step (cost S d pad)), Trace (graph S d pad)
      (encode (.petal k (rootPetal k))) p (encode (.petal k (rootPetal k))) ∧ 0<p.length := by
  have old := G2W2ActualBouquetV21.short_cycle (b:=S.b k) (r:=S.r k) ha
  have p := lift_petal_walk (d:=d) (pad:=pad) k old
  obtain ⟨u,l,hit,tr,hr,hb⟩ := Walk.exists_trace p
  have e : u=encode (.petal k (rootPetal k)) := by simpa [single,rootPetal] using hit
  subst u
  have cnt := counts_length l
  exact ⟨l,tr,by omega⟩

theorem cycle_at_mark (dp : 0<d) (ha : ∀ k,0<S.a k) (k : Fin (m+1)) :
    ∃ C : Cycle (graph S d pad), ∀ z∈vertices C.steps,level (decode z)=level (decode (mark (S:=S) (pad:=pad) dp k)) := by
  rcases Fin.eq_zero_or_eq_succ k with h|⟨k,h⟩
  · rw [h]
    obtain ⟨p,tr,pos⟩ := clock_closed_trace (S:=S) (pad:=pad) dp
    exact closed_extract_level tr pos
  · rw [h]
    obtain ⟨p,tr,pos⟩ := petal_closed_trace (d:=d) (pad:=pad) k (ha k)
    exact closed_extract_level tr pos

theorem mark_level_injective (dp : 0<d) :
    Function.Injective (fun k : Fin (m+1) => level (decode (mark (S:=S) (pad:=pad) dp k))) := by
  intro i j he
  rcases Fin.eq_zero_or_eq_succ i with h|⟨i,h⟩ <;> rcases Fin.eq_zero_or_eq_succ j with g|⟨j,g⟩
  · rw [h,g]
  · rw [h,g] at he
    simp [mark,zeroClock,level] at he
    omega
  · rw [h,g] at he
    simp [mark,zeroClock,level] at he
  · rw [h,g] at he ⊢
    simp [mark,level] at he
    exact congrArg Fin.succ (Fin.ext (by omega))

noncomputable def chosenCycle (dp : 0<d) (ha : ∀ k,0<S.a k) (k : Fin (m+1)) :
    Cycle (graph S d pad) :=
  Classical.choose (cycle_at_mark dp ha k)

theorem chosen_cycle_level (dp : 0<d) (ha : ∀ k,0<S.a k) (k : Fin (m+1))
    (z : Fin (cost S d pad)) (hz : z∈vertices (chosenCycle dp ha k).steps) :
    level (decode z)=level (decode (mark (S:=S) (pad:=pad) dp k)) :=
  Classical.choose_spec (cycle_at_mark dp ha k) z hz

theorem packed_attained (dp : 0<d) (ha : ∀ k,0<S.a k) : Packing (graph S d pad) (m+1) := by
  refine ⟨chosenCycle dp ha,?_⟩
  intro i j ne z hi hj
  have hi' := chosen_cycle_level dp ha i z hi
  have hj' := chosen_cycle_level dp ha j z hj
  exact ne (mark_level_injective dp (hi'.symm.trans hj'))

theorem feedback_lower (dp : 0<d) (ha : ∀ k,0<S.a k) (H : Finset (Fin (cost S d pad)))
    (h : Feedback (graph S d pad) H) : m+1≤H.card := by
  classical
  have each (k : Fin (m+1)) := h (chosenCycle dp ha k).start (chosenCycle dp ha k).steps (chosenCycle dp ha k).simple
  let g (k : Fin (m+1)) : ↥H := ⟨Classical.choose (each k),(Classical.choose_spec (each k)).1⟩
  have inj : Function.Injective g := by
    intro i j eq
    have hi := chosen_cycle_level dp ha i (g i).val (Classical.choose_spec (each i)).2
    have hj := chosen_cycle_level dp ha j (g j).val (Classical.choose_spec (each j)).2
    rw [eq] at hi
    exact mark_level_injective dp (hi.symm.trans hj)
  have le := Fintype.card_le_of_injective g inj
  simpa [Fintype.card_coe] using le

theorem packing_feedback_exact (dp : 0<d) (ha : ∀ k,0<S.a k) :
    Packing (graph S d pad) (m+1) ∧
    (∀ k,Packing (graph S d pad) k→k≤m+1) ∧
    (∃ H : Finset (Fin (cost S d pad)),H.card=m+1 ∧ Feedback (graph S d pad) H) ∧
    (∀ H : Finset (Fin (cost S d pad)),Feedback (graph S d pad) H→m+1≤H.card) :=
  ⟨packed_attained dp ha,fun k h=>packed_upper dp h,⟨marks S d pad dp,marks_card dp,marks_feedback dp⟩,
    feedback_lower dp ha⟩

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.clock_closed_trace
#print axioms ILR.G2Jan01.LongClock.lift_petal_walk
#print axioms ILR.G2Jan01.LongClock.packed_attained
#print axioms ILR.G2Jan01.LongClock.feedback_lower
#print axioms ILR.G2Jan01.LongClock.packing_feedback_exact

