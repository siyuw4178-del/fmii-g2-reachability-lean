import G2Jan01K2ActualAssembly

namespace ILR.G2Jan01.Fiber

/-- Reflected version of the exterior separator for the right endpoint. -/
theorem sector_guard_offset_right (v a b p base : G) (H n : Nat) (sgn : Int)
    (pos : 0<detN a b) (pa : 0<len (inc a)) (pb : 0<len (inc b)) (pv : 0<len (inc v))
    (vN : v.1+v.2≤n) (baseN : base.1+base.2≤6*n) (Hbig : 7*n*n<H)
    (adj : 0≤detN v a ∨ 0≤detN b v)
    (unit : sgn=1 ∨ sgn= -1) (strict : 0<sgn*detN v b)
    (big : (H:Int)*detN a b≤height (inc a) (inc p))
    (other : 0≤height (inc p) (inc b)) :
    (n:Int)*len (inc v)<sgn*detN v (base.1+p.1,base.2+p.2) := by
  have quiet : 0≤sgn*detN v a := by
    rcases unit with unit|unit
    · rw [unit,Int.one_mul] at strict ⊢
      rcases adj with h|h
      · exact h
      · have h' := height_antisymm (inc v) (inc b)
        change detN v b= -detN b v at h'
        omega
    · rw [unit,Int.neg_one_mul] at strict ⊢
      have one := height_antisymm (inc v) (inc b)
      change detN v b= -height (inc b) (inc v) at one
      have h := slope_order_trans pa pb pv (show 0≤height (inc a) (inc b) by exact Int.le_of_lt pos)
        (show 0≤height (inc b) (inc v) by omega)
      have two := height_antisymm (inc v) (inc a)
      change detN v a= -height (inc a) (inc v) at two
      omega
  change 0<sgn*height (inc v) (inc b) at strict
  change 0≤sgn*height (inc v) (inc a) at quiet
  have hz : 0≤(H:Int) := by omega
  have scaled : scale (detN a b) (inc p)=plus (scale (height (inc a) (inc p)) (inc b))
    (scale (height (inc p) (inc b)) (inc a)) := by
    have q := cramer_identity (inc a) (inc b) (inc p)
    apply Prod.ext
    · have qr := congrArg Prod.fst q
      simp only [scale,plus] at qr ⊢
      change detN a b*(inc p).1=_ 
      change detN a b*(inc p).1=_ at qr
      omega
    · have qr := congrArg Prod.snd q
      simp only [scale,plus] at qr ⊢
      change detN a b*(inc p).2=_ 
      change detN a b*(inc p).2=_ at qr
      omega
  have high := scaled_sector_guard (inc v) (inc b) (inc a) (inc p) (detN a b)
    (height (inc a) (inc p)) (height (inc p) (inc b)) H sgn pos big other hz
    (by omega) quiet scaled
  obtain ⟨lo,hi⟩ := natHeight_bound v base
  have whole : inc (base.1+p.1,base.2+p.2)=plus (inc base) (inc p) := by
    apply Prod.ext <;> simp [inc,plus,Int.ofNat_add]
  change (n:Int)*len (inc v)<sgn*height (inc v) (inc (base.1+p.1,base.2+p.2))
  rw [whole,height_add,Int.mul_add]
  have vb : len (inc v)≤(n:Int) := by simp [len,inc]; omega
  have bb : len (inc base)≤6*(n:Int) := by simp [len,inc]; omega
  have base0 : 0≤len (inc base) := by simp [len,inc]; omega
  have cost := Int.mul_le_mul vb bb base0 (by omega : 0≤(n:Int))
  have cost2 := Int.mul_le_mul_of_nonneg_left vb (show 0≤(n:Int) by omega)
  have cost3 : (n:Int)*(6*(n:Int))=6*((n:Int)*n) := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have Hbig' : (7:Int)*n*n<H := by exact_mod_cast Hbig
  have h7 : (7:Int)*n*n=6*((n:Int)*n)+(n:Int)*n := by simp only [Int.mul_assoc]; omega
  have hbase : -(len (inc v)*len (inc base))≤sgn*height (inc v) (inc base) := by
    rcases unit with h|h
    · rwa [h,Int.one_mul]
    · rw [h,Int.neg_one_mul]; omega
  rw [cost3] at cost
  omega

theorem cramer_large_fee (a b : G) (xs : List G) (H : Nat)
    (pos : 0<detN a b) (ap : 0<len (inc a)) (bp : 0<len (inc b))
    (big : (H:Int)*detN a b≤height (mass xs) (inc b)) (other : 0≤height (inc a) (mass xs)) :
    H≤fee xs := by
  let D := detN a b
  let A := height (mass xs) (inc b)
  let B := height (inc a) (mass xs)
  have ee := len_positive_scale (inc a) (inc b) (mass xs)
  rw [len_mass] at ee
  change D*(fee xs:Int)=A*len (inc a)+B*len (inc b) at ee
  change (H:Int)*D≤A at big
  have A0 : 0≤A := by
    have hh := Int.mul_nonneg (show 0≤(H:Int) by omega) (show 0≤D by omega)
    omega
  have h1 := Int.mul_le_mul_of_nonneg_left (show 1≤len (inc a) by omega) A0
  rw [Int.mul_one] at h1
  have h2 := Int.mul_nonneg (show 0≤B from other) (show 0≤len (inc b) by omega)
  have cut : (H:Int)*D≤(fee xs:Int)*D := by rw [Int.mul_comm (fee xs:Int) D]; omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right cut pos)

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.sector_guard_offset_right
#print axioms ILR.G2Jan01.Fiber.cramer_large_fee
