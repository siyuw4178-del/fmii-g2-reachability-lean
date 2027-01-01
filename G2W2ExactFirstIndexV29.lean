import G2W2PetalCutV28

/-! Signed G2/W2 §2.3: exact first raw-step index of the actual graph,
not a growth estimate.  For positive P, (T+P)/P is the natural
expression for ceil((T+1)/P). -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

def commonPeriod (D : Spec m) : Nat :=
  ((List.finRange m).map D.q).foldr Nat.lcm 1

private theorem fold_lcm_divides (L : List Nat) (j : Nat) :
    L.foldr Nat.lcm 1∣j ↔ ∀ q ∈ L, q∣j := by
  induction L with
  | nil => simp
  | cons p L ih =>
    change Nat.lcm p (L.foldr Nat.lcm 1)∣j ↔ ∀ q ∈ p::L, q∣j
    constructor
    · intro hd q hq
      have dl := Nat.dvd_trans (Nat.dvd_lcm_left p (L.foldr Nat.lcm 1)) hd
      have dr := Nat.dvd_trans (Nat.dvd_lcm_right p (L.foldr Nat.lcm 1)) hd
      rcases List.mem_cons.mp hq with e|e
      · rwa [e]
      · exact ih.mp dr q e
    · intro hs
      exact Nat.lcm_dvd (hs p (by simp)) (ih.mpr (fun q hq => hs q (by simp [hq])))

private theorem fold_lcm_positive (L : List Nat) (h : ∀ q ∈ L, 0<q) :
    0<L.foldr Nat.lcm 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have p0 := h p (by simp)
    have s0 := ih (fun q hq => h q (by simp [hq]))
    change 0<Nat.lcm p (L.foldr Nat.lcm 1)
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem common_period_divides (D : Spec m) (j : Nat) :
    commonPeriod D∣j ↔ ∀ k, D.q k∣j := by
  rw [commonPeriod,fold_lcm_divides]
  constructor
  · intro h k
    exact h (D.q k) (List.mem_map.mpr ⟨k,by simp [List.finRange],rfl⟩)
  · intro h q hq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    exact h k

theorem common_period_pos (D : Spec m) (h : ∀ k, Shape D k) : 0<commonPeriod D := by
  unfold commonPeriod
  apply fold_lcm_positive
  intro q hq
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
  exact (h k).qpos

private theorem quotient_succ (T P : Nat) (hp : 0<P) :
    (T+P)/P=T/P+1 := by
  have hw := Nat.add_mul_div_left T 1 hp
  simpa only [Nat.mul_one] using hw

private theorem first_multiple_Cut (T P N : Nat) (hp : 0<P) :
    (∃ j, T<j ∧ j+j≤N ∧ P∣j) ↔ 2*P*((T+P)/P)≤N := by
  let k := (T+P)/P
  have hk : k=T/P+1 := quotient_succ T P hp
  have above : T<k*P :=
    (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have form : 2*P*k=k*P+k*P := by
    rw [Nat.mul_assoc,Nat.mul_comm P k,Nat.two_mul]
  change (∃ j, T<j ∧ j+j≤N ∧ P∣j) ↔ 2*P*k≤N
  rw [form]
  constructor
  · rintro ⟨j,long,small,div⟩
    obtain ⟨i,rfl⟩ := div
    have ilarge : T/P<i :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm i P])
    have ki := Nat.mul_le_mul_left P (show k≤i by omega)
    rw [Nat.mul_comm P k] at ki
    omega
  · intro h
    exact ⟨k*P,above,h,⟨k,Nat.mul_comm _ _⟩⟩

def firstIndex (D : Spec m) : Nat :=
  2*commonPeriod D*((D.T+commonPeriod D)/commonPeriod D)

theorem actual_firstIndex_exact (D : Spec m) (N : Nat) (Tpos : 0<D.T)
    (sh : ∀ k, Shape D k) (cop : ∀ k, Nat.gcd (D.q k) (D.a k-1)=1)
    (bud : ClockBudget D) :
    IsReachableIn (graph D) (inputs D) N ↔ firstIndex D≤N := by
  rw [actual_full_state_moduli_cut D N Tpos sh cop bud]
  have collide :
      (∃ j, D.T<j ∧ j+j≤N ∧ ∀ k, D.q k∣j) ↔
      (∃ j, D.T<j ∧ j+j≤N ∧ commonPeriod D∣j) := by
    constructor
    · rintro ⟨j,t,n,p⟩
      exact ⟨j,t,n,(common_period_divides D j).mpr p⟩
    · rintro ⟨j,t,n,p⟩
      exact ⟨j,t,n,(common_period_divides D j).mp p⟩
  rw [collide]
  exact first_multiple_Cut D.T (commonPeriod D) N (common_period_pos D sh)

theorem first_is_double_period (D : Spec m) (Tsmall : D.T<commonPeriod D) :
    firstIndex D=2*commonPeriod D := by
  rw [firstIndex,quotient_succ _ _ (by omega),Nat.div_eq_of_lt Tsmall]
  simp

theorem finite_signed_interceptor (D : Spec m) (Tpos : 0<D.T)
    (sh : ∀ k, Shape D k) (cop : ∀ k, Nat.gcd (D.q k) (D.a k-1)=1)
    (bud : ClockBudget D) :
    (cost D=3+D.A+2*D.T+((List.finRange m).map (fun k => D.a k+D.b k+D.r k)).sum) ∧
      IsReachableIn (graph D) (inputs D) (firstIndex D) ∧
      (∀ N<firstIndex D, ¬IsReachableIn (graph D) (inputs D) N) := by
  refine ⟨exact_state_formula D (fun k => by have h := (sh k).b2; omega),
    (actual_firstIndex_exact D (firstIndex D) Tpos sh cop bud).mpr (Nat.le_refl _),?_⟩
  intro N h no
  have cap := (actual_firstIndex_exact D N Tpos sh cop bud).mp no
  omega

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.common_period_divides
#print axioms ILR.G2W2SharedV22.common_period_pos
#print axioms ILR.G2W2SharedV22.actual_firstIndex_exact
#print axioms ILR.G2W2SharedV22.first_is_double_period
#print axioms ILR.G2W2SharedV22.finite_signed_interceptor
