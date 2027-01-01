import G2Jan01Trace

/-!
Machine-checked fixed-k upper bound for the original FM-II graph semantics.
The theorem assumes exactly that any two genuine simple directed state cycles
meet. The two input colors remain joined within each original input channel.
-/
namespace ILR.G2Jan01

theorem Trace.to_last_edge_walk {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) {U : Support n} {i j : Nat} (start : Walk G U i j u) :
    Walk G U (i + redCount p) (j + blueCount p) w := by
  induction h generalizing i j with
  | nil v => simpa [redCount,blueCount] using start
  | @cons u v w c p he htail ih =>
    cases c
    · have hblue : G.blue u v = true := he
      simpa [redCount,blueCount,Nat.add_assoc] using (ih (Walk.blue start hblue))
    · have hred : G.red u v = true := he
      simpa [redCount,blueCount,Nat.add_assoc] using (ih (Walk.red start hred))

theorem Walk.exists_trace {G : Graph n} {U : Support n} {i j : Nat} {w : Fin n}
    (h : Walk G U i j w) :
    ∃ u p, U u = true ∧ Trace G u p w ∧ redCount p = i ∧ blueCount p = j := by
  induction h with
  | start h =>
    exact ⟨_,[],h,Trace.nil _,rfl,rfl⟩
  | @red i j u v hw he ih =>
    obtain ⟨a,p,ha,hp,hr,hb⟩ := ih
    refine ⟨a,p++[(true,v)],ha,hp.append (Trace.cons he (Trace.nil _)),?_,?_⟩
    · simp [redCount,hr]
    · simp [blueCount,hb]
  | @blue i j u v hw he ih =>
    obtain ⟨a,p,ha,hp,hr,hb⟩ := ih
    refine ⟨a,p++[(false,v)],ha,hp.append (Trace.cons he (Trace.nil _)),?_,?_⟩
    · simp [redCount,hr]
    · simp [blueCount,hb]

def entry (U : InputSupport n) (isRed : Bool) (u : Fin n) : Bool :=
  if isRed then U.red u else U.blue u

def totalRed (c : Bool) (p : List (Step n)) : Nat :=
  redCount p + (if c then 1 else 0)

def totalBlue (c : Bool) (p : List (Step n)) : Nat :=
  blueCount p + (if c then 0 else 1)

theorem total_counts_length (c : Bool) (p : List (Step n)) :
    totalRed c p + totalBlue c p = p.length + 1 := by
  have e := counts_length p
  cases c <;> simp [totalRed,totalBlue] <;> omega

theorem inputSet_iff_physical_trace (G : Graph n) (U : InputSupport n) (i j : Nat) (w : Fin n) :
    inputSet G U i j w = true ↔
      ∃ c u p, entry U c u = true ∧ Trace G u p w ∧ totalRed c p = i ∧ totalBlue c p = j := by
  rw [inputSet_iff_walk]
  constructor
  · intro h
    cases h with
    | @red i j v h =>
      obtain ⟨u,p,hu,hp,hr,hb⟩ := Walk.exists_trace h
      exact ⟨true,u,p,hu,hp,by simp [totalRed,hr],by simp [totalBlue,hb]⟩
    | @blue i j v h =>
      obtain ⟨u,p,hu,hp,hr,hb⟩ := Walk.exists_trace h
      exact ⟨false,u,p,hu,hp,by simp [totalRed,hr],by simp [totalBlue,hb]⟩
  · rintro ⟨c,u,p,hu,hp,hr,hb⟩
    rw [←hr,←hb]
    cases c
    · have he : U.blue u = true := hu
      have h := hp.to_last_edge_walk (Walk.start he)
      have w : Walk G U.blue (redCount p) (blueCount p) w := by simpa using h
      exact InputWalk.blue w
    · have he : U.red u = true := hu
      have h := hp.to_last_edge_walk (Walk.start he)
      have w : Walk G U.red (redCount p) (blueCount p) w := by simpa using h
      exact InputWalk.red w

/-- One genuine shortening step at the same physical input channel with
no change to its colors, connectivity, branching, or dimension budget. -/
theorem packing_one_shrink_at_cell (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostOne G) (i j : Nat) (s : Fin n)
    (tooLarge : n < i+j) (iso : IsPoint (inputSet G U i j) s) :
    ∃ r b, 0<r+b ∧ r+b<i+j ∧ IsPoint (inputSet G U r b) s := by
  obtain ⟨c,u,p,entryHit,hp,hr,hb⟩ :=
    (inputSet_iff_physical_trace G U i j s).mp iso.hit
  have old : i+j=p.length+1 := by
    simpa [hr,hb] using total_counts_length c p
  have plen : n ≤ p.length := by omega
  obtain ⟨pref,cyc,suff,x,hdec,hpref,hcycle,hsuff⟩ := hp.extract_of_length plen
  let reduced := pref ++ suff
  let r := totalRed c reduced
  let b := totalBlue c reduced
  have eqR : r + redCount cyc = i := by
    rw [hdec] at hr
    simp only [totalRed,redCount_append] at hr
    simp only [r,reduced,totalRed,redCount_append]
    omega
  have eqB : b + blueCount cyc = j := by
    rw [hdec] at hb
    simp only [totalBlue,blueCount_append] at hb
    simp only [b,reduced,totalBlue,blueCount_append]
    omega
  have newLen : r+b = reduced.length + 1 := total_counts_length c reduced
  have ps : cyc.length + (reduced.length+1) = i+j := by
    rw [old,hdec]
    simp only [reduced,List.length_append]
    omega
  have cycpos : 0 < cyc.length := hcycle.1
  refine ⟨r,b,by omega,by omega,?_⟩
  intro v
  by_cases same : v = s
  · subst v
    have dest : inputSet G U r b s = true :=
      (inputSet_iff_physical_trace G U r b s).mpr ⟨c,u,reduced,entryHit,hpref.append hsuff,rfl,rfl⟩
    simpa [single] using dest
  · have absent : inputSet G U i j v = false := by
      simpa [single,same] using iso v
    cases hv : inputSet G U r b v with
    | false => simp [single,same]
    | true =>
      exfalso
      obtain ⟨d,z,q,hz,hq,hqr,hqb⟩ := (inputSet_iff_physical_trace G U r b v).mp hv
      have qLen : q.length+1=r+b := by
        simpa [hqr,hqb] using (total_counts_length d q).symm
      have longer : n < cyc.length + (q.length+1) := by omega
      obtain ⟨q', ext, er, eb⟩ := hq.insert_cycle_of_sum pack longer hcycle
      have rr : totalRed d q' = i := by
        simp only [totalRed] at hqr ⊢
        omega
      have bb : totalBlue d q' = j := by
        simp only [totalBlue] at hqb ⊢
        omega
      have bad : inputSet G U i j v = true :=
        (inputSet_iff_physical_trace G U i j v).mpr ⟨d,z,q',hz,ext,rr,bb⟩
      simp [absent] at bad

/-- A true singleton support can always be witnessed at one positive cell
of total degree at most n, using the same channel, when packing is ≤ 1. -/
theorem packing_one_same_channel_n (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostOne G) (i j : Nat) (s : Fin n) (nonzero : 0<i+j)
    (iso : IsPoint (inputSet G U i j) s) :
    ∃ r b, 0<r+b ∧ r+b≤n ∧ IsPoint (inputSet G U r b) s := by
  have every : ∀ N : Nat, ∀ i j : Nat, i+j=N → 0<i+j →
      IsPoint (inputSet G U i j) s →
        ∃ r b, 0<r+b ∧ r+b≤n ∧ IsPoint (inputSet G U r b) s := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro a b eq ab hIso
      by_cases fits : a+b≤n
      · exact ⟨a,b,ab,fits,hIso⟩
      · obtain ⟨r,q,pos,less,hq⟩ := packing_one_shrink_at_cell G U pack a b s (by omega) hIso
        exact ih (r+q) (by omega) r q rfl pos hq
  exact every (i+j) i j rfl nonzero iso

/-- Original all-state local reachability follows with horizon n. No
rank-one-antichain assumption is needed in the packing-one case. -/
theorem packing_one_locally_reachable_n (G : Graph n) (U : Inputs n m)
    (npos : 0<n) (pack : PackingAtMostOne G) (h : LocallyReachable G U) :
    IsReachableIn G U n := by
  obtain ⟨N,hN,all⟩ := h
  refine ⟨npos,?_⟩
  intro s
  obtain ⟨k,i,j,hpos,_,hi⟩ := all s
  obtain ⟨r,b,hp,hb,hs⟩ := packing_one_same_channel_n G (U k) pack i.val j.val s hpos hi
  exact ⟨k,⟨r,by omega⟩,⟨b,by omega⟩,hp,hb,hs⟩

end ILR.G2Jan01

#print axioms ILR.G2Jan01.inputSet_iff_physical_trace
#print axioms ILR.G2Jan01.packing_one_shrink_at_cell
#print axioms ILR.G2Jan01.packing_one_same_channel_n
#print axioms ILR.G2Jan01.packing_one_locally_reachable_n
