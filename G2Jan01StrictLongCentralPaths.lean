import G2Jan01StrictLongCentralCore

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X : Nat}

abbrev pre (j : Nat) (h : j≤d) : Fin (cost d X) := ⟨j,by unfold cost;omega⟩
abbrev onClock (j : Nat) (h : j<2*d) : Fin (cost d X) := ⟨d+1+j,by unfold cost;omega⟩
abbrev onMask (j : Nat) (h : j≤d) : Fin (cost d X) := ⟨3*d+2+j,by unfold cost;omega⟩

theorem lead_walk (j : Nat) (h : j≤d) : Walk (graph d X) (single root) 0 j (pre j h) := by
  induction j with
  | zero => exact .start (by simp [single])
  | succ j ih =>
    have p := ih (by omega)
    refine .blue p ((actual_blue _ _).mpr ?_)
    exact Or.inl ⟨by change j<d;omega,rfl⟩

theorem enter_clock (hd : 3≤d) : Walk (graph d X) (single root) 1 d (onClock 0 (by omega)) := by
  exact .red (lead_walk d le_rfl) ((actual_red _ _).mpr (Or.inl ⟨rfl,rfl⟩))

theorem clock_partial (hd : 3≤d) {x y : Nat}
    (w : Walk (graph d X) (single root) x y (onClock 0 (by omega)))
    (j : Nat) (hj : j<2*d) :
    Walk (graph d X) (single root) (x+min j d) (y+(j-d)) (onClock j hj) := by
  induction j with
  | zero => simpa using w
  | succ j ih =>
    have p := ih (by omega)
    by_cases h : j<d
    · have e : (graph d X).red (onClock j (by omega)) (onClock (j+1) hj)=true := by
        apply (actual_red _ _).mpr
        right;left
        exact ⟨by simp,by change d+1+j<2*d+1;omega,by change d+1+(j+1)=d+1+j+1;omega⟩
      rw [show min (j+1) d=min j d+1 by omega,show j+1-d=j-d by omega]
      simpa [Nat.add_assoc] using (Walk.red p e)
    · have e : (graph d X).blue (onClock j (by omega)) (onClock (j+1) hj)=true := by
        apply (actual_blue _ _).mpr
        right;left
        exact ⟨by change 2*d+1≤d+1+j;omega,by change d+1+j<3*d;omega,rfl⟩
      rw [show min (j+1) d=min j d by omega,show j+1-d=j-d+1 by omega]
      simpa [Nat.add_assoc] using (Walk.blue p e)

theorem clock_loops (hd : 3≤d) (t : Nat) :
    Walk (graph d X) (single root) (1+d*t) (d+d*t) (onClock 0 (by omega)) := by
  induction t with
  | zero=>simpa using enter_clock (X:=X) hd
  | succ t ih =>
    have p := clock_partial hd ih (2*d-1) (by omega)
    have er : (graph d X).blue (onClock (2*d-1) (by omega)) (onClock 0 (by omega))=true := by
      apply (actual_blue _ _).mpr
      right;right;left
      exact ⟨by change d+1+(2*d-1)=3*d;omega,rfl⟩
    have h := Walk.blue p er
    rw [show min (2*d-1) d=d by omega,show 2*d-1-d=d-1 by omega] at h
    convert h using 1 <;> simp only [Nat.mul_succ] <;> omega

theorem target_hit (hd : 3≤d) (t : Nat) :
    Walk (graph d X) (single root) (d+d*t) (d+1+d*t) target := by
  have p := clock_partial hd (clock_loops (X:=X) hd t) (d-1) (by omega)
  have er : (graph d X).blue (onClock (d-1) (by omega)) target=true := by
    apply (actual_blue _ _).mpr
    right;right;right;left
    exact ⟨by change d+1+(d-1)=2*d;omega,rfl⟩
  have h := Walk.blue p er
  rw [show min (d-1) d=d-1 by omega,show d-1-d=0 by omega] at h
  convert h using 1 <;> omega

theorem mask_walk (j : Nat) (hj : j≤d) :
    Walk (graph d X) (single root) j (d+1) (onMask j hj) := by
  induction j with
  | zero =>
    exact .blue (lead_walk d le_rfl) ((actual_blue _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))
  | succ j ih =>
    have p := ih (by omega)
    refine .red p ((actual_red _ _).mpr ?_)
    right;right;left
    exact ⟨by simp,by change 3*d+2+j<4*d+2;omega,rfl⟩

theorem first_mask_hit : Walk (graph d X) (single root) d (d+1) mask := by
  have p := mask_walk (X:=X) d le_rfl
  convert p using 1
  apply Fin.ext
  change 4*d+2=3*d+2+d
  omega

theorem target_ray (hd : 3≤d) (x y : Nat)
    (p : Walk (graph d X) (single root) x y target) :
    ∃ t,x=d+d*t ∧ y=d+1+d*t := by
  have q := walk_sound hd p
  change Info d X (3*d+1) x y at q
  unfold Info at q
  rcases q with q|q|⟨t,j,js,ju,jx,jy⟩|⟨q,t,qx,qy⟩|q|q|q|q|q|q
  all_goals try omega
  exact ⟨t,qx,qy⟩

/-- The clock SCC cannot compete on its dedicated target ray: adding
integer multiples of its true period length leaves exactly the wrong
coordinate phase. This is the actual vertex trace, not a word abstraction. -/
theorem central_diagonal_clear (hd : 3≤d) (t : Nat) (v : Fin (cost d X))
    (p : Walk (graph d X) (single root) (d+d*t) (d+1+d*t) v) :
    v=target ∨ (t=0 ∧ v=mask) := by
  have q := walk_sound hd p
  unfold Info at q
  rcases q with q|q|⟨s,j,js,ju,jx,jy⟩|⟨q,s,qx,qy⟩|q|q|q|q|q|q
  all_goals try (exfalso;omega)
  · have h : min j d + (j-d) = j := by omega
    have eq : d*(t+t)+d = d*(s+s)+j := by
      rw [Nat.mul_add,Nat.mul_add]
      omega
    have eq' : (2*d)*t+d=(2*d)*s+j := by convert eq using 1 <;> ring
    have eq2 : ((2*d)*t+d)%(2*d) = ((2*d)*s+j)%(2*d) := congrArg (fun z=>z%(2*d)) eq'
    have eq3 : d=j := by
      -- The coefficient of 2d is an integer; j lies in the complete period.
      have left : ((2*d)*t+d)%(2*d)=d := by
        rw [Nat.add_mod]
        simp [Nat.mul_mod_right,Nat.mod_eq_of_lt (show d<2*d by omega)]
      have right : ((2*d)*s+j)%(2*d)=j := by
        rw [Nat.add_mod]
        simp [Nat.mul_mod_right,Nat.mod_eq_of_lt js]
      rw [left,right] at eq2
      exact eq2
    omega
  · exact Or.inl (Fin.ext q)
  · right
    have dt : d*t=0 := by omega
    have hz : t=0 := (Nat.mul_eq_zero.mp dt).resolve_left (by omega)
    refine ⟨hz,Fin.ext ?_⟩
    rw [hz,Nat.mul_zero] at q
    exact by change v.val=4*d+2;omega

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.clock_loops
#print axioms ILR.G2Jan01.Strict.LongCentral.target_hit
#print axioms ILR.G2Jan01.Strict.LongCentral.first_mask_hit
#print axioms ILR.G2Jan01.Strict.LongCentral.central_diagonal_clear

