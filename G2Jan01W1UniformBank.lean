import G2Jan01W1AMGM

namespace ILR.G2Jan01.W1

/-- Finite monotonicity of (A/d)^d up to A/e, proved through the
elementary logarithmic tangent bound, not differentiability or
an unformalized asymptotic comparison. -/
theorem bank_power_monotone (A : ℝ) (d q : Nat) (ap : 0<A) (dp : 0<d)
    (dq : d≤q) (subcritical : (q:ℝ)≤A/Real.exp 1) :
    (A/(d:ℝ))^d≤(A/(q:ℝ))^q := by
  have dr : (0:ℝ)<(d:ℝ) := Nat.cast_pos.mpr dp
  have qr : (0:ℝ)<(q:ℝ) := Nat.cast_pos.mpr (dp.trans_le dq)
  have dle : (d:ℝ)≤(q:ℝ) := Nat.cast_le.mpr dq
  have ad : 0<A/(d:ℝ) := div_pos ap dr
  have aq : 0<A/(q:ℝ) := div_pos ap qr
  have qd : 0<(q:ℝ)/(d:ℝ) := div_pos qr dr
  have expLe : Real.exp 1≤A/(q:ℝ) := by
    apply (le_div_iff₀ qr).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp subcritical
  have lg : 1≤Real.log (A/(q:ℝ)) := (Real.le_log_iff_exp_le aq).mpr expLe
  have ratio : A/(d:ℝ)=(A/(q:ℝ))*((q:ℝ)/(d:ℝ)) := by
    rw [div_mul_div_comm,div_mul_eq_div_div]
    field_simp [qr.ne']
  have tangent := Real.log_le_sub_one_of_pos qd
  have t := mul_le_mul_of_nonneg_left tangent dr.le
  rw [mul_sub,mul_div_cancel₀ _ dr.ne',mul_one] at t
  have nonneg := mul_nonneg (sub_nonneg.mpr dle) (sub_nonneg.mpr lg)
  have upper : (d:ℝ)*Real.log (A/(q:ℝ))+((q:ℝ)-(d:ℝ)) ≤
      (q:ℝ)*Real.log (A/(q:ℝ)) := by
    have e : (q:ℝ)*Real.log (A/(q:ℝ)) -
        ((d:ℝ)*Real.log (A/(q:ℝ)) + ((q:ℝ)-(d:ℝ))) =
      ((q:ℝ)-(d:ℝ))*(Real.log (A/(q:ℝ))-1) := by ring
    exact sub_nonneg.mp (e ▸ nonneg)
  apply (Real.log_le_log_iff (pow_pos ad _) (pow_pos aq _)).mp
  rw [Real.log_pow,Real.log_pow]
  calc
    (d:ℝ)*Real.log (A/(d:ℝ)) =
        (d:ℝ)*Real.log (A/(q:ℝ))+(d:ℝ)*Real.log ((q:ℝ)/(d:ℝ)) := by
      conv_lhs => rw [ratio,Real.log_mul aq.ne' qd.ne',mul_add]
    _ ≤ (d:ℝ)*Real.log (A/(q:ℝ))+((q:ℝ)-(d:ℝ)) := add_le_add_left t _
    _ ≤ (q:ℝ)*Real.log (A/(q:ℝ)) := upper

/-- W1 (1), finite subcritical bound with the exact stated leading
exponent 2k−1 and original state budget. -/
theorem canonical_direction_uniform (G : Graph n) (u : Fiber.G) (k : Nat)
    (up : Primitive u) (pack : PackingBound G k) (real : ∃ z,EligibleZero G u z)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1) :
    ((directionBank (canonicalBank G u)*dirLen u:Nat):ℝ)≤
      ((2*(n:ℝ))/((2*k-1:Nat):ℝ))^(2*k-1) := by
  obtain ⟨d0,dle,le⟩ := canonical_direction_AMGM G u k up pack real
  have n0 : 0<n := by obtain ⟨z,_⟩ := real; exact Fin.pos z
  have A0 : 0<2*(n:ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr n0)
  exact le.trans (bank_power_monotone _ _ _ A0 d0 (by omega) subcritical)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.canonical_direction_uniform
#print axioms ILR.G2Jan01.W1.bank_power_monotone
