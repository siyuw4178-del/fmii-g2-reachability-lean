import G2Jan01SparsePaidThreeLines

/-!
Local verified components for W1c (two cyclic components). These declarations
assume actual common vertices on the surviving trace and actual simple loop
data. They do not assume a reachability-set interpolation: all removed
counts are restored by literal loop insertions. The geometric budget and SCC
classification of the whole W1c proof are separate tasks.
-/
namespace ILR.G2Jan01

theorem Trace.splice_true_cycle {G : Graph n} {u w o x : Fin n} {p c : List (Step n)}
    (h : Trace G u p w) (cy : SimpleCycle G o c)
    (hc : x ∈ vertices c) (hp : x ∈ u :: vertices p) (k : Nat) :
    ∃ p', Trace G u p' w ∧ (vertices p ⊆ vertices p') ∧
      redCount p'=redCount p+k*redCount c ∧
      blueCount p'=blueCount p+k*blueCount c := by
  obtain ⟨pref,suff,eqP,pre,post⟩ := h.split_at_vertex hp
  obtain ⟨cl,cr,eqC,_,lc,rc⟩ := cy.2.1.split_at_destination hc
  let turn := cr++cl
  let p' := pref ++ Sparse.repeated turn k ++ suff
  refine ⟨p', (pre.append (Sparse.repeat_trace (rc.append lc) k)).append post,?_,?_,?_⟩
  · intro y hy
    simp only [p',vertices_append,List.mem_append] at *
    rw [eqP,vertices_append,List.mem_append] at hy
    rcases hy with hy | hy
    · exact Or.inl (Or.inl hy)
    · exact Or.inr hy
  · have er : redCount turn = redCount c := by
      simp only [turn,redCount_append,eqC]
      omega
    simp [p',Sparse.repeat_red,eqP,er,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · have eb : blueCount turn = blueCount c := by
      simp only [turn,blueCount_append,eqC]
      omega
    simp [p',Sparse.repeat_blue,eqP,eb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

abbrev PaidCycle (n : Nat) := Fin n × List (Step n) × Nat
def paidRed (xs : List (PaidCycle n)) : Nat := (xs.map (fun c => c.2.2 * redCount c.2.1)).sum
def paidBlue (xs : List (PaidCycle n)) : Nat := (xs.map (fun c => c.2.2 * blueCount c.2.1)).sum

/-- An arbitrary finite list of actual removed cycles and their arbitrary
multiplicities can be pumped into the same surviving true path, provided it
already meets each cycle. Visitation inclusion is maintained after every splice. -/
theorem Trace.splice_cycle_family {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (xs : List (PaidCycle n)) (h : Trace G u p w)
    (data : ∀ c, c ∈ xs → SimpleCycle G c.1 c.2.1 ∧
      ∃ z, z ∈ vertices c.2.1 ∧ z ∈ u :: vertices p) :
    ∃ p', Trace G u p' w ∧ (vertices p ⊆ vertices p') ∧
      redCount p'=redCount p+paidRed xs ∧ blueCount p'=blueCount p+paidBlue xs := by
  induction xs generalizing p with
  | nil =>
    exact ⟨p,h,fun _ hx => hx,by simp [paidRed],by simp [paidBlue]⟩
  | cons hd tl ih =>
    obtain ⟨cycle,z,hz,ht⟩ := data hd (by simp)
    obtain ⟨q,hq,keepq,redq,blueq⟩ := h.splice_true_cycle cycle hz ht hd.2.2
    have dataQ : ∀ c, c ∈ tl → SimpleCycle G c.1 c.2.1 ∧
        ∃ z, z ∈ vertices c.2.1 ∧ z ∈ u :: vertices q := by
      intro c hc
      obtain ⟨simple,z,hz,ht⟩ := data c (List.mem_cons_of_mem hd hc)
      refine ⟨simple,z,hz,?_⟩
      rcases List.mem_cons.mp ht with atU | inOld
      · exact List.mem_cons.mpr (Or.inl atU)
      · exact List.mem_cons_of_mem _ (keepq inOld)
    obtain ⟨p',hp,keepp,redp,bluep⟩ := ih hq dataQ
    refine ⟨p',hp,(fun _ hz => keepp (keepq hz)),?_,?_⟩
    · simp only [paidRed,List.map_cons,List.sum_cons] at redp ⊢
      omega
    · simp only [paidBlue,List.map_cons,List.sum_cons] at bluep ⊢
      omega

/-- Removed true cycles preserve the original input head and input color;
they add exactly their complete two-coordinate fee to the original channel. -/
theorem inputSet_add_paid_cycles {G : Graph n} {U : InputSupport n} {u w : Fin n}
    {p : List (Step n)} {c : Bool} (xs : List (PaidCycle n))
    (hit : entry U c u = true) (h : Trace G u p w)
    (data : ∀ d, d ∈ xs → SimpleCycle G d.1 d.2.1 ∧
      ∃ z, z ∈ vertices d.2.1 ∧ z ∈ u :: vertices p) :
    inputSet G U (totalRed c p+paidRed xs) (totalBlue c p+paidBlue xs) w = true := by
  obtain ⟨p',hp,_,red,blue⟩ := h.splice_cycle_family xs data
  apply (inputSet_iff_physical_trace G U _ _ _).mpr
  exact ⟨c,u,p',hit,hp,(by simp [totalRed,red,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]),
    (by simp [totalBlue,blue,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])⟩

private def det (x y : Int × Int) : Int := x.1*y.2-x.2*y.1

/-- A vector in the actual two-ray lattice and in the two oriented det
half-planes has nonnegative integer coefficients in the two given rays.
There are no abstract saturation or large-index approximation hypotheses. -/
theorem cone_lattice_coefficients_nonnegative
    (a b v : Int × Int) (k l : Int)
    (orientation : 0 < det a b) (inA : 0 ≤ det a v) (inB : 0 ≤ det v b)
    (c1 : v.1=k*a.1+l*b.1) (c2 : v.2=k*a.2+l*b.2) :
    0 ≤ k ∧ 0 ≤ l := by
  have ka : det v b = k*det a b := by
    unfold det
    rw [c1,c2]
    simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  have la : det a v = l*det a b := by
    unfold det
    rw [c1,c2]
    simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  constructor
  · by_cases pos : 0 ≤ k
    · exact pos
    · have neg := Int.mul_lt_mul_of_pos_right (show k<0 by omega) orientation
      rw [Int.zero_mul] at neg
      omega
  · by_cases pos : 0 ≤ l
    · exact pos
    · have neg := Int.mul_lt_mul_of_pos_right (show l<0 by omega) orientation
      rw [Int.zero_mul] at neg
      omega

end ILR.G2Jan01

#print axioms ILR.G2Jan01.Trace.splice_true_cycle
#print axioms ILR.G2Jan01.Trace.splice_cycle_family
#print axioms ILR.G2Jan01.inputSet_add_paid_cycles
#print axioms ILR.G2Jan01.cone_lattice_coefficients_nonnegative
