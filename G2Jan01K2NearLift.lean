import G2Jan01K2CubicCase32

namespace ILR.G2Jan01.Fiber

/-- W2b §3.3: lift a signed short representative to the length window by
an actual integral number of a-turns, preserving the original exact
determinant height and the selected batch congruence. -/
theorem near_length_lift (Ds : List G) (a : G) (n e T R : Nat)
    (all : GenBudget n Ds) (ha : a∈Ds) (ap : 0<len (inc a)) (ep : 0<e)
    (base : G) (r : List G) (rDs : ∀ v∈r, v∈Ds) (rFee : fee r≤R)
    {m : V} (along : Along (inc a) (minus m (mass r)))
    (long : (max (T+e*n) (base.1+base.2+R+e*n):Nat)<len (plus (inc base) m)) :
    ∃ ys : List G, ∃ l : Nat, (∀ v∈ys, v∈Ds) ∧
      T≤base.1+base.2+fee ys ∧
      base.1+base.2+fee ys≤max (T+e*n) (base.1+base.2+R+e*n) ∧
      m=plus (mass ys) (scale ((l*e:Nat):Int) (inc a)) ∧
      height (inc a) (mass ys)=height (inc a) m := by
  let D := len (inc a)
  let B := base.1+base.2
  let Ar := (B:Int)+(fee r:Int)-(T:Int)
  obtain ⟨t,eq⟩ := along
  obtain ⟨k,k0,above,cong,upper⟩ := lift_scaled Ar D e 0 t ap (by omega)
  let xs := r++List.replicate k.toNat a
  have memb : ∀ v∈xs, v∈Ds := by
    intro v h
    rcases List.mem_append.mp h with h|h
    · exact rDs v h
    · exact (List.eq_of_mem_replicate h).symm ▸ ha
  have ym : mass xs=plus (mass r) (scale k (inc a)) := by
    simp only [xs,mass_append,mass_repeat,Int.toNat_of_nonneg k0]
  have feeR := len_mass xs
  rw [ym,len_plus,len_scale,len_mass] at feeR
  change (fee r:Int)+k*D=(fee xs:Int) at feeR
  have low : T≤B+fee xs := by
    change (0:Int)*D≤Ar+k*D at above
    rw [Int.zero_mul] at above
    have h : Ar=(B:Int)+(fee r:Int)-(T:Int) := rfl
    omega
  have dn : D≤(n:Int) := by
    have q := all a ha
    simp only [D,len,inc]; omega
  have high : B+fee xs≤max (T+e*n) (B+R+e*n) := by
    rcases upper with h|h
    · have ee : Ar+k*D<(e:Int)*D := by simpa using h
      have qq := Int.mul_le_mul_of_nonneg_left dn (show 0≤(e:Int) by omega)
      have hA : Ar=(B:Int)+(fee r:Int)-(T:Int) := rfl
      have bound : B+fee xs≤T+e*n := by omega
      exact Nat.le_trans bound (Nat.le_max_left _ _)
    · have kk := Int.mul_le_mul (show k≤(e:Int) by omega) dn (show 0≤D by omega) (show 0≤(e:Int) by omega)
      exact Nat.le_trans (show B+fee xs≤B+R+e*n by omega) (Nat.le_max_right _ _)
  obtain ⟨l,hl⟩ := cong
  have diff : minus m (mass xs)=scale (t-k) (inc a) := by
    rw [ym]
    have eqr := congrArg Prod.fst eq
    have eqb := congrArg Prod.snd eq
    apply Prod.ext
    · simp only [minus,plus,scale,Int.sub_mul] at eqr ⊢
      omega
    · simp only [minus,plus,scale,Int.sub_mul] at eqb ⊢
      omega
  have mm : m=plus (mass xs) (scale (t-k) (inc a)) := by
    apply Prod.ext
    · have rr := congrArg Prod.fst diff
      simp only [minus,scale,plus] at rr ⊢
      omega
    · have rr := congrArg Prod.snd diff
      simp only [minus,scale,plus] at rr ⊢
      omega
  have oldlen : len (plus (inc base) m)=len (inc base)+len (mass xs)+(t-k)*D := by
    conv => lhs; rw [mm,len_plus,len_plus,len_scale]
    dsimp [D]
    omega
  have bLen : len (inc base)=(B:Int) := by simp [B,len,inc,Int.ofNat_add]
  rw [bLen,len_mass] at oldlen
  have more : 0<t-k := by
    by_cases neg : 0<t-k
    · exact neg
    · have lo := Int.mul_nonpos_of_nonpos_of_nonneg (show t-k≤0 by omega) (show 0≤D by omega)
      change (max (T+e*n) (B+R+e*n):Nat)<len (plus (inc base) m) at long
      omega
  have l0 : 0≤l := by
    by_cases h : 0≤l
    · exact h
    · have q := Int.mul_nonneg (show 0≤(e:Int) by omega) (show 0≤-l by omega)
      rw [Int.mul_neg] at q
      omega
  refine ⟨xs,l.toNat,memb,low,high,?_,?_⟩
  · rw [Int.ofNat_mul,Int.toNat_of_nonneg l0,Int.mul_comm l (e:Int),←hl]
    exact mm
  · have h := congrArg (fun v : V => height (inc a) v) diff
    change height (inc a) (minus m (mass xs))=height (inc a) (scale (t-k) (inc a)) at h
    rw [height_sub,height_scale,height_self,Int.mul_zero] at h
    omega

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.near_length_lift
