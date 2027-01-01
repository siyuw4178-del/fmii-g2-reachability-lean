import G2Jan01K2BatchSelector

namespace ILR.G2Jan01.Fiber

theorem cramer_identity (a b p : V) :
    scale (height a b) p=plus (scale (height p b) a) (scale (height a p) b) := by
  apply Prod.ext <;>
    simp only [scale,plus,height,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega

theorem natHeight_bound (v p : G) :
    -(len (inc v)*len (inc p))≤height (inc v) (inc p) ∧
    height (inc v) (inc p)≤len (inc v)*len (inc p) := by
  have r := Int.mul_nonneg (show 0≤(v.1:Int) by omega) (show 0≤(p.1:Int) by omega)
  have s := Int.mul_nonneg (show 0≤(v.1:Int) by omega) (show 0≤(p.2:Int) by omega)
  have t := Int.mul_nonneg (show 0≤(v.2:Int) by omega) (show 0≤(p.1:Int) by omega)
  have u := Int.mul_nonneg (show 0≤(v.2:Int) by omega) (show 0≤(p.2:Int) by omega)
  simp only [len,inc,height,Int.mul_add,Int.add_mul]
  omega

theorem sector_guard_offset (v a b p base : G) (H n : Nat) (sgn : Int)
    (pos : 0<detN a b) (pa : 0<len (inc a)) (pb : 0<len (inc b)) (pv : 0<len (inc v))
    (vN : v.1+v.2≤n)
    (baseN : base.1+base.2≤6*n)
    (Hbig : 7*n*n<H)
    (adj : 0≤detN v a ∨ 0≤detN b v)
    (unit : sgn=1 ∨ sgn= -1)
    (strict : 0<sgn*detN v a)
    (big : (H:Int)*detN a b≤height (inc p) (inc b))
    (other : 0≤height (inc a) (inc p)) :
    (n:Int)*len (inc v)<sgn*detN v (base.1+p.1,base.2+p.2) := by
  have quiet : 0≤sgn*detN v b := neighbor_guard_sign pa pb pv (by exact Int.le_of_lt pos) adj sgn unit strict
  change 0<sgn*height (inc v) (inc a) at strict
  change 0≤sgn*height (inc v) (inc b) at quiet
  have H0 : 0≤(H:Int) := by omega
  have high := scaled_sector_guard (inc v) (inc a) (inc b) (inc p) (detN a b)
    (height (inc p) (inc b)) (height (inc a) (inc p)) H sgn pos big other H0 (by omega) quiet
    (cramer_identity _ _ _)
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

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.cramer_identity
#print axioms ILR.G2Jan01.Fiber.sector_guard_offset
