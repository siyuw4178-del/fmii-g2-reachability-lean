import G2Jan01StrictClockMaskBound

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {base T pad m : Nat} {H : Graph m} {b : Fin m}

noncomputable abbrev wholeGraph (base T pad : Nat) (H : Graph m) (b : Fin m) :=
  oneBridgeGraph (graph base T pad) H root b false

abbrev wholeRoot : Fin (cost base T pad+m) := (root : Fin (cost base T pad)).castAdd m

noncomputable def wholeInputs (base T pad m : Nat) : Inputs (cost base T pad+m) 1 :=
  fun _=>⟨single wholeRoot,empty⟩

theorem walk_from_root_trace {n : Nat} {G : Graph n} {u v : Fin n} {i j : Nat}
    (h : Walk G (single u) i j v) :
    ∃ p : List (Step n),Trace G u p v ∧ redCount p=i ∧ blueCount p=j := by
  obtain ⟨w,p,hit,tr,r,b⟩ := Walk.exists_trace h
  have eq : w=u := by simpa [single] using hit
  subst w
  exact ⟨p,tr,r,b⟩

theorem walk_of_trace {n : Nat} {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (h : Trace G u p v) :
    Walk G (single u) (redCount p) (blueCount p) v := by
  have hp := h.to_last_edge_walk (Walk.start (by simp [single]) : Walk G (single u) 0 0 u)
  simpa using hp

/-- Exact support on the entire left side, even after the actual blue
distribution branch is attached. The bridge is one-way. -/
theorem whole_left_walk_iff (hb : 4≤base) (x y : Nat) (v : Fin (cost base T pad)) :
    Walk (wholeGraph base T pad H b) (single wholeRoot) x y (v.castAdd m) ↔
    Info base T pad v.val x y := by
  constructor
  · intro h
    obtain ⟨p,tr,rx,byy⟩ := walk_from_root_trace h
    rcases bridge_trace_cases tr with ⟨l,r,q,el,er,eq,ht⟩|
      ⟨l,r,q,el,er,eq,ht⟩|⟨l,r,q,s,el,er,eq,hl,hr⟩
    · have rootEq : l=root := by
        apply Fin.ext
        have h := congrArg (fun z : Fin (cost base T pad+m)=>z.val) el.symm
        simpa using h
      have endEq : r=v := by
        apply Fin.ext
        have h := congrArg (fun z : Fin (cost base T pad+m)=>z.val) er.symm
        simpa using h
      subst l
      subst r
      have a := walk_of_trace ht
      rw [eq,red_liftL] at rx
      rw [eq,blue_liftL] at byy
      rw [rx,byy] at a
      exact actual_walk_sound hb a
    · exact False.elim (left_right_ne root l el)
    · exact False.elim (left_right_ne v r er)
  · intro hit
    have p := actual_walk_complete hb hit
    obtain ⟨q,t,rx,byy⟩ := walk_from_root_trace p
    have lift : Trace (wholeGraph base T pad H b) wholeRoot (q.map (liftL m)) (v.castAdd m) :=
      lift_trace_left t
    have a := walk_of_trace lift
    simpa only [red_liftL,blue_liftL,rx,byy] using a

/-- The right side's entire support is the true right-block walk support,
shifted by exactly one physical blue bridge; no phantom root entry. -/
theorem whole_right_walk_iff (hb : 4≤base) (x y : Nat) (v : Fin m) :
    Walk (wholeGraph base T pad H b) (single wholeRoot) x y (v.natAdd (cost base T pad)) ↔
      ∃ j,y=j+1 ∧ Walk H (single b) x j v := by
  constructor
  · intro h
    obtain ⟨p,tr,rx,byy⟩ := walk_from_root_trace h
    obtain ⟨l,r,tl,hr,er,eb⟩ := bridge_trace_counts tr
    have q := actual_walk_sound hb (walk_of_trace tl)
    have z : redCount l=0 ∧ blueCount l=0 := by simpa [Info] using q
    have a := walk_of_trace hr
    refine ⟨blueCount r,?_,?_⟩
    · simp [z.1,z.2] at eb
      omega
    · have e : redCount r=x := by simp [z.1,z.2] at er;omega
      rwa [e] at a
  · rintro ⟨j,rfl,h⟩
    obtain ⟨r,hr,rx,rb⟩ := walk_from_root_trace h
    have tl : Trace (graph base T pad) root [] root := .nil _
    have tr : Trace (wholeGraph base T pad H b) wholeRoot
        ([((false : Bool),b.natAdd (cost base T pad))]++r.map (liftR (cost base T pad)))
        (v.natAdd (cost base T pad)) := by
      simpa using (bridge_trace_assemble (red:=false) tl hr)
    have h := walk_of_trace tr
    simp [redCount,blueCount,rx,rb,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at h
    exact h

theorem whole_input_iff (x y : Nat) (v : Fin (cost base T pad+m)) :
    inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) (x+1) y v=true ↔
      Walk (wholeGraph base T pad H b) (single wholeRoot) x y v := by
  rw [inputSet_iff_walk]
  constructor
  · intro p
    cases p with
    | red h=> exact h
    | blue h=>exact False.elim (walk_empty h)
  · intro h
    exact .red h

theorem whole_zero_red (y : Nat) (v : Fin (cost base T pad+m)) :
    inputSet (wholeGraph base T pad H b) (wholeInputs base T pad m 0) 0 y v=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have p := (inputSet_iff_walk _ _ _ _ _).mp e
  cases p
  case blue h=>exact walk_empty h

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.whole_left_walk_iff
#print axioms ILR.G2Jan01.Strict.ClockMask.whole_right_walk_iff
#print axioms ILR.G2Jan01.Strict.ClockMask.whole_input_iff

