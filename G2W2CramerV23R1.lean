import Lean

/-! Signed G2/W2 §2.3, Cramer's rule for the actual path after an
entry jump. The two coordinates cR,cB are the entire fixed path,
not the different W1 slot rectangle. -/
namespace ILR.G2W2DiagonalV23

private theorem ge_of_pos_product {q x : Int} (qp : 0<q) (h : 0≤q*x) : 0≤x := by
  by_cases h0 : 0≤x
  · exact h0
  · have lt := Int.mul_lt_mul_of_pos_left (show x<0 by omega) qp
    rw [Int.mul_zero] at lt
    omega

theorem int_saturate {a b r q j cR cB : Int}
    (ha : 2≤a) (rb : 2*r≤b) (r0 : 0≤r) (qp : 0<q) (det : q=a*b-r)
    (cR0 : 0≤cR) (cB0 : 0≤cB) (hR : 2*cR≤j) (hB : 2*cB≤j)
    (matchPhase : q ∣ a*(j-cB)-(j-cR)) :
    ∃ k l : Int, 0≤k ∧ 0≤l ∧ j=cR+k*a+l*r ∧ j=cB+k+l*b := by
  obtain ⟨l,hl⟩ := matchPhase
  let k := j-cB-l*b
  have Hb : j-cB = k+l*b := by dsimp [k]; omega
  have Hr : j-cR = k*a+l*r := by
    have h := congrArg (fun z : Int => a*z) Hb
    change a*(j-cB)=a*(k+l*b) at h
    rw [det,Int.sub_mul] at hl
    simp only [Int.mul_add,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h hl ⊢
    omega
  have b0 : 0≤b := by omega
  have j0 : 0≤j := by omega
  have lN : q*l=(a-1)*j-a*cB+cR := by
    simp only [Int.mul_sub,Int.sub_mul,Int.one_mul] at hl ⊢
    omega
  have kN : q*k=(b-r)*j-b*cR+r*cB := by
    have h1 := congrArg (fun z : Int => b*z) Hr
    have h2 := congrArg (fun z : Int => r*z) Hb
    change b*(j-cR)=b*(k*a+l*r) at h1
    change r*(j-cB)=r*(k+l*b) at h2
    rw [det]
    simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      at h1 h2 ⊢
    omega
  have hL1 := Int.mul_le_mul_of_nonneg_right (show a≤2*(a-1) by omega) j0
  have hL2 := Int.mul_le_mul_of_nonneg_left hB (show 0≤a by omega)
  have hK1 := Int.mul_le_mul_of_nonneg_right (show b≤2*(b-r) by omega) j0
  have hK2 := Int.mul_le_mul_of_nonneg_left hR b0
  have hKR := Int.mul_nonneg r0 cB0
  have eL1 : 2*(a-1)*j=2*((a-1)*j) := Int.mul_assoc .. 
  have eL2 : a*(2*cB)=2*(a*cB) := Int.mul_left_comm ..
  have eK1 : 2*(b-r)*j=2*((b-r)*j) := Int.mul_assoc ..
  have eK2 : b*(2*cR)=2*(b*cR) := Int.mul_left_comm ..
  rw [eL1] at hL1
  rw [eL2] at hL2
  rw [eK1] at hK1
  rw [eK2] at hK2
  exact ⟨k,l,ge_of_pos_product qp (by omega),ge_of_pos_product qp (by omega),by omega,by omega⟩

theorem nat_saturate {a b r q j cR cB : Nat}
    (ha : 2≤a) (rb : 2*r≤b) (qp : 0<q) (det : q+r=a*b)
    (hR : 2*cR≤j) (hB : 2*cB≤j)
    (matchPhase : (q:Int) ∣ (a:Int)*((j:Int)-cB)-((j:Int)-cR)) :
    ∃ k l : Nat, j=cR+k*a+l*r ∧ j=cB+k+l*b := by
  have detZ : (q:Int)=(a:Int)*b-r := by
    have D := congrArg Int.ofNat det
    simp only [Int.ofNat_add,Int.ofNat_mul] at D
    omega
  obtain ⟨k,l,k0,l0,hk,hl⟩ := int_saturate (a:=(a:Int)) (b:=(b:Int)) (r:=(r:Int))
    (q:=(q:Int)) (j:=(j:Int)) (cR:=(cR:Int)) (cB:=(cB:Int))
    (by omega) (by omega) (by omega) (by omega) detZ
    (by omega) (by omega) (by omega) (by omega) matchPhase
  refine ⟨k.toNat,l.toNat,Int.ofNat_inj.mp ?_,Int.ofNat_inj.mp ?_⟩
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.toNat_of_nonneg l0] using hk
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.toNat_of_nonneg l0] using hl

end ILR.G2W2DiagonalV23

#print axioms ILR.G2W2DiagonalV23.int_saturate
#print axioms ILR.G2W2DiagonalV23.nat_saturate
