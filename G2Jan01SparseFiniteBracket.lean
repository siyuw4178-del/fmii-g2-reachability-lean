import G2Jan01SparseCRT

/-! Full finite reachability result for the actual disconnected sparse W1
construction, with exact physical size and arbitrary padding to the same n.
The target lower bound and all-state upper bound are deliberately distinct. -/
namespace ILR.G2Jan01.Sparse

theorem sparse_all_states_upper (As : List ThetaSpec) (T pad : Nat)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T) :
    IsReachableIn (sparseGraph As T pad) (sparseInputs As T pad)
      (2*(T+thetaPeriod As)+2) := by
  let B := nonclock As T pad
  let N := 2*(T+thetaPeriod As)+2
  have N1 : 1≤N := by omega
  refine ⟨by change 0<N; omega,?_⟩
  intro v
  change Fin (3+B.size) at v
  rcases fin_join_cases v with ⟨c,rfl⟩ | ⟨w,rfl⟩
  · let d := if c.val=0 then 1 else if c.val=1 then 2 else 0
    have d2 : d≤2 := by dsimp [d]; split; omega; split <;> omega
    obtain ⟨j,jT,jP,all⟩ := theta_crt_bounded As cop inv T d
    have no : NoHit B (j+d) j := (nonclock_at_late_line As T pad j d d2 jT budget).mpr all
    have pat : clockPattern c (j+d) j := by
      have c3 := c.isLt
      have jp : 0<j := by omega
      unfold clockPattern
      dsimp [d]
      split
      · omega
      · split <;> omega
    have iso := (clock_main_point_iff B c (j+d) j).mpr ⟨pat,no⟩
    refine ⟨0, ⟨j+d,by omega⟩,⟨j,by omega⟩,
      by change 0<j+d+j; omega,by change j+d+j≤N; dsimp [N]; omega,?_⟩
    exact iso
  · refine ⟨w.succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,
      by change 1+0≤N; omega,?_⟩
    exact private_one_step B w

theorem sparse_target_lower (As : List ThetaSpec) (T pad N : Nat)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T)
    (reachable : IsReachableIn (sparseGraph As T pad) (sparseInputs As T pad) N) :
    2*thetaPeriod As≤N := by
  let B := nonclock As T pad
  let target : Fin (3+B.size) := (2:Fin 3).castAdd B.size
  obtain ⟨k,i,j,_,total,iso⟩ := reachable.2 target
  have kcases := Fin.eq_zero_or_eq_succ k
  rcases kcases with zero | ⟨w,succ⟩
  · subst k
    have point : IsPoint (inputSet (joinGraph clockGraph B.graph) (joinInput clockInput B.input)
        i.val j.val) ((2:Fin 3).castAdd B.size) := iso
    obtain ⟨pat,no⟩ := (clock_main_point_iff B (2:Fin 3) i.val j.val).mp point
    have same : i.val=j.val ∧ 0<j.val := by
      unfold clockPattern at pat
      simp at pat
      omega
    have jT : T<j.val := by
      by_cases h : T<j.val
      · exact h
      · rw [same.1] at no
        exact False.elim (nonclock_early_competitor As T pad j.val same.2 (by omega) no)
    have nz : NoHit B (j.val+0) j.val := by simpa [same.1] using no
    have div := (nonclock_at_late_line As T pad j.val 0 (by decide) jT budget).mp nz
    have every : ∀ S∈As, (S.q:Int)∣(j.val:Int) := by
      intro S mem
      apply slope_cancel S (inv S mem) j.val
      simpa using div S mem
    obtain ⟨z,hz⟩ := full_period_dvd As cop (j.val:Int) every
    have pp := theta_period_pos As
    have z1 : 1≤z := by
      by_cases p : 1≤z
      · exact p
      · have h := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤(thetaPeriod As:Int) by omega) (show z≤0 by omega)
        omega
    have bound := Int.mul_le_mul_of_nonneg_left z1 (show 0≤(thetaPeriod As:Int) by omega)
    rw [Int.mul_one] at bound
    omega
  · subst k
    have bad := private_never_clock B w (2:Fin 3) i.val j.val
    have hit := iso.hit
    change inputSet (joinGraph clockGraph B.graph) (joinInput (emptyInput 3) (pointInput w))
      i.val j.val ((2:Fin 3).castAdd B.size)=true at hit
    simp [bad] at hit

/-- Exact finite n-padding transport to the original ILR model. Padding
is paid in real states and is made reachable by separate one-step channels. -/
theorem sparse_same_n_bracket (As : List ThetaSpec) (T n : Nat)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T)
    (fit : 3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum≤n) :
    ∃ (m : Nat) (G : Graph n) (U : Inputs n m),
      IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) := by
  let pad := n-(3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum)
  have exact_n : 3+(nonclock As T pad).size=n := by
    rw [sparse_exact_size]
    dsimp [pad]
    omega
  have ex : ∃ (m : Nat) (G : Graph (3+(nonclock As T pad).size))
      (U : Inputs (3+(nonclock As T pad).size) m),
      IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) :=
    ⟨_,sparseGraph As T pad,sparseInputs As T pad,
      sparse_all_states_upper As T pad cop inv budget,
      fun N => sparse_target_lower As T pad N cop inv budget⟩
  rwa [exact_n] at ex

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.sparse_all_states_upper
#print axioms ILR.G2Jan01.Sparse.sparse_target_lower
#print axioms ILR.G2Jan01.Sparse.sparse_same_n_bracket
