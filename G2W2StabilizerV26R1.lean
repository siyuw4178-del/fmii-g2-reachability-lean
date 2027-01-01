import G2W2RotSpectrumV25R1

/-! Signed G2/W2 §2.1's unique head of the only non-singleton circular
run. The possible one blue point adjacent at the far end changes
neither the head nor its trivial translational stabilizer. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

def Head (D : Spec m) (k : Fin m) (z : Int) : Prop :=
  RotSpectrum D k z ∧ RotSpectrum D k (z+1) ∧ ¬ RotSpectrum D k (z-1)

private theorem blue_outside_bound (D : Spec m) (k : Fin m) (H : Shape D k)
    (t : Int) (ht : t<(D.b k:Int)) :
    (D.a k:Int)*t-(D.r k:Int)≤(D.q k:Int)-(D.a k:Int) := by
  have h0 : 0≤(D.a k:Int) := by omega
  have e := Int.mul_le_mul_of_nonneg_left (show t+1≤(D.b k:Int) by omega) h0
  rw [Int.mul_add,Int.mul_one] at e
  rw [H.detInt]
  omega

theorem head_zero (D : Spec m) (k : Fin m) (H : Shape D k) : Head D k 0 := by
  let a : Int := D.a k
  let q : Int := D.q k
  have a2 : 2≤a := by have h := H.a2; dsimp [a]; omega
  have aq : a+1<q := by have h := H.q_wide; dsimp [a,q]; omega
  refine ⟨(canonical_rotSpectrum D k H 0 (by omega) (show 0<q by omega)).mpr (.inl (show 0≤a by omega)),
    (canonical_rotSpectrum D k H 1 (by omega) (show 1<q by omega)).mpr (.inl (show 1≤a by omega)),?_⟩
  intro neg
  change RotSpectrum D k (-1) at neg
  have e : (-1:Int)%q=q-1 := by
    change (-(1:Int))%q=q-1
    rw [Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (show 0≤q-1 by omega) (show q-1<q by omega)]
  have n := (rotSpectrum_reduce D k (-1)).mpr neg
  change RotSpectrum D k ((-1)%q) at n
  rw [e] at n
  rcases (canonical_rotSpectrum D k H (q-1) (by omega) (show q-1<q by omega)).mp n with xa|⟨t,_,tb,eq⟩
  · change q-1≤a at xa
    omega
  · have cap := blue_outside_bound D k H t tb
    change (D.a k:Int)*t-(D.r k:Int)≤q-a at cap
    omega

theorem head_normal_unique (D : Spec m) (k : Fin m) (H : Shape D k)
    (z : Int) (z0 : 0≤z) (zq : z<(D.q k:Int)) (head : Head D k z) :
    z=0 := by
  let a : Int := D.a k
  let b : Int := D.b k
  let r : Int := D.r k
  let q : Int := D.q k
  have a2 : 2≤a := by have h := H.a2; dsimp [a]; omega
  have a0 : 0≤a := by omega
  change z<q at zq
  obtain ⟨here,nxt,prv⟩ := head
  have hh := (canonical_rotSpectrum D k H z z0 zq).mp here
  change z≤a ∨ ∃ t:Int, 2≤t ∧ t<b ∧ z=a*t-r at hh
  by_cases za : z≤a
  · by_cases ez : z=0
    · exact ez
    have zeroLess : 0≤z-1 := by omega
    have zLess : z-1<q := by omega
    have prev := (canonical_rotSpectrum D k H (z-1) zeroLess zLess).mpr
      (.inl (show z-1≤a by omega))
    exact (prv prev).elim
  obtain ⟨t,_,tb,eq⟩ := hh.resolve_left za
  have bound : a*t-r≤q-a := blue_outside_bound D k H t tb
  have nxtq : z+1<q := by omega
  have nxt0 : 0≤z+1 := by omega
  have hn := (canonical_rotSpectrum D k H (z+1) nxt0 nxtq).mp nxt
  change z+1≤a ∨ ∃ u:Int, 2≤u ∧ u<b ∧ z+1=a*u-r at hn
  obtain ⟨u,_,_,e⟩ := hn.resolve_left (by omega)
  by_cases le : u≤t
  · have broke := Int.mul_le_mul_of_nonneg_left le a0
    omega
  · have broke := Int.mul_le_mul_of_nonneg_left (show t+1≤u by omega) a0
    rw [Int.mul_add,Int.mul_one] at broke
    omega

theorem head_mod_unique (D : Spec m) (k : Fin m) (H : Shape D k)
    (z : Int) (head : Head D k z) : z%(D.q k:Int)=0 := by
  let q : Int := D.q k
  have qp : 0<q := by have b := H.qpos; dsimp [q]; omega
  have p0 : 0≤z%q := Int.emod_nonneg _ (by omega)
  have pq : z%q<q := Int.emod_lt_of_pos _ qp
  obtain ⟨first,nxt,prv⟩ := head
  apply head_normal_unique D k H (z%q) p0 pq
  exact ⟨(rotSpectrum_reduce D k z).mpr first,
    (rotSpectrum_congr D k (Int.emod_add_emod z q 1)).mpr nxt,
    fun h => prv ((rotSpectrum_congr D k (Int.emod_sub_emod z q 1)).mp h)⟩

def Stable (D : Spec m) (k : Fin m) (t : Int) : Prop :=
  ∀ z, RotSpectrum D k (z-t) ↔ RotSpectrum D k z

theorem actual_stabilizer_trivial (D : Spec m) (k : Fin m) (H : Shape D k) (t : Int) :
    Stable D k t ↔ (D.q k:Int)∣t := by
  constructor
  · intro e
    obtain ⟨A,B,C⟩ := head_zero D k H
    have f : Head D k (-t) := by
      refine ⟨?_,?_ ,?_⟩
      · simpa only [Int.zero_sub] using (e 0).mpr A
      · have b := (e 1).mpr B
        rwa [show 1-t=-t+1 by omega] at b
      · intro c
        exact C ((e (0-1)).mp (by
          rw [show 0-1-t=-t-1 by omega]; exact c))
    exact Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero (head_mod_unique D k H (-t) f))
  · intro dt z
    apply rotSpectrum_congr D k
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show z-t-z= -t by omega]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr dt)

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.head_zero
#print axioms ILR.G2W2SharedV22.head_normal_unique
#print axioms ILR.G2W2SharedV22.actual_stabilizer_trivial
