import G2W2DiagonalEndpointsV27
import G2W2StabilizerV26R1

/-! Signed G2/W2 §2.3: no physical competitor in a petal iff its
modulus divides the diagonal index. All finite graph/period/feeder
proofs used below are already physical statements. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

private theorem stable_of_oneway (D : Spec m) (k : Fin m) (H : Shape D k) (s : Int)
    (step : ∀ z, RotSpectrum D k z → RotSpectrum D k (z-s)) : Stable D k s := by
  have iter (z : Int) (p : RotSpectrum D k z) (n : Nat) :
      RotSpectrum D k (z-(n:Int)*s) := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      have got := step _ ih
      have eq : z-(n:Int)*s-s=z-(Nat.succ n:Int)*s := by
        rw [Int.ofNat_succ,Int.add_mul,Int.one_mul]
        omega
      rwa [eq] at got
  intro z
  refine ⟨?_ ,step z⟩
  intro m0
  have qp : 1≤D.q k := H.qpos
  have hp := iter (z-s) m0 (D.q k-1)
  have eq : z-s-((D.q k-1:Nat):Int)*s=z-(D.q k:Int)*s := by
    rw [Int.ofNat_sub qp,Int.sub_mul,Int.ofNat_one,Int.one_mul]
    omega
  rw [eq] at hp
  have cong : (z-(D.q k:Int)*s)%(D.q k:Int)=z%(D.q k:Int) := by
    rw [Int.sub_eq_add_neg,← Int.mul_neg,Int.add_mul_emod_self_left]
  exact (rotSpectrum_congr D k cong).mp hp

theorem petal_clear_div_weight (D : Spec m) (k : Fin m) (H : Shape D k)
    (j : Nat) (rj : 6*D.a k≤j) (bj : 4*D.b k+2≤j) :
    (∀ w : Fin (sizePetal D k), ¬PaidPetal D k w j j) ↔
      (D.q k:Int)∣weight (D.a k) j j := by
  let s := weight (D.a k) j j
  let q : Int := D.q k
  let a : Int := D.a k
  constructor
  · intro no
    have kept (w : Fin (sizePetal D k)) : inSpectrum D k (phi D k w-s) := by
      by_cases e : inSpectrum D k (phi D k w-s)
      · exact e
      · exact (no w ((actual_diagonal_petal_iff_miss D k H w j rj bj).mpr e)).elim
    have backward : ∀ z, RotSpectrum D k z → RotSpectrum D k (z-s) := by
      intro z pre
      change inSpectrum D k (z-a) at pre
      change inSpectrum D k (z-s-a)
      obtain ⟨w,h⟩ := pre
      have hw : (phi D k w)%q=(z-a)%q := by
        change (phi D k w)%(D.q k:Int)=(z-a)%q
        rwa [phi_raw,Int.emod_emod]
      have hs := (Int.emod_sub_cancel_right s).mpr hw
      rw [show z-a-s=z-s-a by omega] at hs
      exact (spectrum_congr D k hs).mp (kept w)
    exact (actual_stabilizer_trivial D k H s).mp (stable_of_oneway D k H s backward)
  · intro yes w hit
    have eq : (phi D k w-s)%q=(phi D k w)%q := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [show phi D k w-s-phi D k w= -s by omega]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr yes)
    have own : inSpectrum D k (phi D k w) := by
      refine ⟨w,?_⟩
      rw [phi_raw,Int.emod_emod]
    exact ((actual_diagonal_petal_iff_miss D k H w j rj bj).mp hit)
      ((spectrum_congr D k eq).mpr own)

theorem petal_clear_exact_div (D : Spec m) (k : Fin m) (H : Shape D k)
    (cop : Nat.gcd (D.q k) (D.a k-1)=1) (j : Nat)
    (rj : 6*D.a k≤j) (bj : 4*D.b k+2≤j) :
    (∀ w : Fin (sizePetal D k), ¬PaidPetal D k w j j) ↔ D.q k∣j := by
  rw [petal_clear_div_weight D k H j rj bj]
  have ht : weight (D.a k) j j=(((D.a k-1)*j:Nat):Int) := by
    rw [weight,Int.ofNat_mul,Int.ofNat_sub (Nat.le_trans (by decide : 1≤2) H.a2),
      Int.sub_mul,Int.ofNat_one,Int.one_mul]
  rw [ht,Int.ofNat_dvd,← G2Gate.effective_iff H.qpos, G2Gate.effective,cop,Nat.div_one]

def ClockBudget (D : Spec m) : Prop := ∀ k, 6*D.a k≤D.T ∧ 4*D.b k+2≤D.T

theorem twenty_suffices (D : Spec m) (B : Nat) (Bpos : 0<B) (T : D.T=20*B)
    (shape : ∀ k, D.a k≤3*B ∧ D.b k≤3*B) : ClockBudget D := by
  intro k
  have g := shape k
  omega

theorem actual_full_state_moduli_cut (D : Spec m) (N : Nat) (Tpos : 0<D.T)
    (sh : ∀ k, Shape D k) (cop : ∀ k, Nat.gcd (D.q k) (D.a k-1)=1)
    (bud : ClockBudget D) :
    IsReachableIn (graph D) (inputs D) N ↔ ∃ j, D.T<j ∧ j+j≤N ∧ ∀ k, D.q k∣j := by
  have needTwo (p : IsReachableIn (graph D) (inputs D) N) : 2≤N := by
    obtain ⟨_,h⟩ := p
    obtain ⟨k,i,j,_,lim,pt⟩ := h (index D .target)
    have main : k=0 := by
      by_cases e : k=0
      · exact e
      · exact (no_private_target D k e i.val j.val pt.hit).elim
    subst k
    have found := (target_coordinates D i.val j.val).mp pt.hit
    change i.val+j.val≤N at lim
    omega
  have divIff (j : Nat) (late : D.T<j) (k : Fin m) :
      (∀ w : Fin (sizePetal D k), ¬PaidPetal D k w j j) ↔ D.q k∣j :=
    petal_clear_exact_div D k (sh k) (cop k) j
      (Nat.le_trans (bud k).1 (Nat.le_of_lt late)) (Nat.le_trans (bud k).2 (Nat.le_of_lt late))
  constructor
  · intro p
    obtain ⟨j,late,small,h⟩ := (actual_full_state_paid_cut D N (needTwo p) Tpos).mp p
    exact ⟨j,late,small,fun k => (divIff j late k).mp (h k)⟩
  · rintro ⟨j,late,small,h⟩
    exact (actual_full_state_paid_cut D N (by omega) Tpos).mpr
      ⟨j,late,small,fun k => (divIff j late k).mpr (h k)⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.petal_clear_div_weight
#print axioms ILR.G2W2SharedV22.petal_clear_exact_div
#print axioms ILR.G2W2SharedV22.twenty_suffices
#print axioms ILR.G2W2SharedV22.actual_full_state_moduli_cut
