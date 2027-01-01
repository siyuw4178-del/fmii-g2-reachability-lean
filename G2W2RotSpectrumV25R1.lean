import G2W2ResidueVerticesV25R2

/-! W2 §2.1's literal residue set after translating its long red
interval to [0,a]. The terminal blue phase wraps to zero, not a
second long block; all other exterior phases keep spacing a. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

def RotSpectrum (D : Spec m) (k : Fin m) (z : Int) : Prop :=
  inSpectrum D k (z-(D.a k:Int))

theorem rotSpectrum_iff_raw (D : Spec m) (k : Fin m) (z : Int) :
    RotSpectrum D k z ↔
    ∃ v : Fin (sizePetal D k), (raw D k v+(D.a k:Int))%(D.q k:Int)=z%(D.q k:Int) := by
  unfold RotSpectrum inSpectrum
  constructor
  · rintro ⟨v,h⟩
    rw [phi_raw] at h
    refine ⟨v,?_⟩
    have eq := Int.add_emod_eq_add_emod_right (D.a k:Int) h
    rwa [Int.sub_add_cancel] at eq
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    rw [phi_raw]
    apply (Int.emod_add_cancel_right (D.a k : Int)).mp
    rwa [Int.sub_add_cancel]

theorem rotSpectrum_reduce (D : Spec m) (k : Fin m) (z : Int) :
    RotSpectrum D k (z%(D.q k:Int)) ↔ RotSpectrum D k z := by
  rw [rotSpectrum_iff_raw,rotSpectrum_iff_raw,Int.emod_emod]

theorem rotSpectrum_congr (D : Spec m) (k : Fin m) {s t : Int}
    (eq : s%(D.q k:Int)=t%(D.q k:Int)) : RotSpectrum D k s ↔ RotSpectrum D k t := by
  rw [rotSpectrum_iff_raw,rotSpectrum_iff_raw,eq]

theorem canonical_rotSpectrum (D : Spec m) (k : Fin m) (H : Shape D k) (z : Int)
    (z0 : 0≤z) (zq : z<(D.q k:Int)) :
    RotSpectrum D k z ↔ z≤(D.a k:Int) ∨
      ∃ t : Int, 2≤t ∧ t<(D.b k:Int) ∧ z=(D.a k:Int)*t-(D.r k:Int) := by
  let a : Int := D.a k
  let b : Int := D.b k
  let r : Int := D.r k
  let q : Int := D.q k
  have pq : 0<q := by have h := H.qpos; dsimp [q]; omega
  have b2 : 2≤b := by have h := H.b2; dsimp [b]; omega
  have a2 : 2≤a := by have h := H.a2; dsimp [a]; omega
  have ro : 0≤r := by dsimp [r]; omega
  have ra : r<a := by have h := H.r_lt; dsimp [r,a]; omega
  have aq : a+1<q := by have h := H.q_wide; dsimp [a,q]; omega
  have det : q=a*b-r := H.detInt
  change z<q at zq
  rw [rotSpectrum_iff_raw]
  change ((∃ v : Fin (sizePetal D k), (raw D k v+a)%q=z%q) ↔
    z≤a ∨ ∃ t : Int, 2≤t ∧ t<b ∧ z=a*t-r)
  rw [Int.emod_eq_of_lt z0 zq]
  constructor
  · rintro ⟨v,hv⟩
    rcases all_raw_phases D k H v with ⟨x,hx,h⟩|⟨t,ht,h⟩
    · change raw D k v=-(x:Int) at h
      have hx' : (x:Int)≤a := Int.ofNat_le.mpr hx
      rw [h,Int.emod_eq_of_lt (show 0≤-(x:Int)+a by omega)
        (show -(x:Int)+a<q by omega)] at hv
      exact .inl (by omega)
    · change raw D k v=a*(t:Int)-r at h
      let y := (t:Int)+1
      have ty : a*(t:Int)-r+a=a*y-r := by
        dsimp [y]
        rw [Int.mul_add,Int.mul_one]
        omega
      have y1 : 1≤y := by dsimp [y]; omega
      have yb : y≤b := by
        change (t:Int)+1≤(D.b k:Int)
        omega
      rw [h,ty] at hv
      by_cases f : y=1
      · rw [f,Int.mul_one,Int.emod_eq_of_lt (show 0≤a-r by omega)
          (show a-r<q by omega)] at hv
        exact .inl (by omega)
      by_cases g : y=b
      · rw [g,←det,Int.emod_self] at hv
        exact .inl (by omega)
      have h0 := Int.mul_le_mul_of_nonneg_left y1 (show 0≤a by omega)
      rw [Int.mul_one] at h0
      have hlt := Int.mul_lt_mul_of_pos_left (show y<b by omega) (show 0<a by omega)
      rw [Int.emod_eq_of_lt (show 0≤a*y-r by omega) (show a*y-r<q by omega)] at hv
      exact .inr ⟨y,by omega,by omega,hv.symm⟩
  · rintro (h|⟨t,h2,hb,he⟩)
    · let x := (a-z).toNat
      have hX : (x:Int)=a-z := Int.toNat_of_nonneg (by omega)
      obtain ⟨v,hv⟩ := raw_red_vertex D k x (Int.ofNat_le.mp (show (x:Int)≤a by omega))
      refine ⟨v,?_⟩
      rw [hv,hX,show -(a-z)+a=z by omega,Int.emod_eq_of_lt z0 zq]
    · let y := (t-1).toNat
      have hY : (y:Int)=t-1 := Int.toNat_of_nonneg (by omega)
      obtain ⟨v,hv⟩ := raw_blue_vertex D k H y (Int.ofNat_lt.mp (show (y:Int)<b by omega))
      refine ⟨v,?_⟩
      change raw D k v=a*(y:Int)-r at hv
      rw [hv,hY,Int.mul_sub,Int.mul_one]
      have hA : a*t-a-r+a=z := by omega
      rw [hA,Int.emod_eq_of_lt z0 zq]

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.rotSpectrum_iff_raw
#print axioms ILR.G2W2SharedV22.canonical_rotSpectrum
