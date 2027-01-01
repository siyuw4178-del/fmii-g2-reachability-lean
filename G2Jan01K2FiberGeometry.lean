import G2Jan01K2FiberFull

/-! Exact rational-free geometric guards of W2/W2b. Rather than assuming
an angle approximation theorem, use integer determinant conservation and
positive total lengths. -/
namespace ILR.G2Jan01.Fiber

def len (p : V) : Int := p.1+p.2

theorem det_height_identity (u v p : V) :
    height u p*len v-height v p*len u=height u v*len p := by
  simp only [height,len,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

/-- Two distinct actual integer directions cannot both be close to a
supercubic target. The result is exact and does not use real divisions. -/
theorem two_near_length_bound (u v p : V) (n K : Nat)
    (ul : 0<len u) (un : len u≤n) (vl : 0<len v) (vn : len v≤n)
    (pl : 0≤len p) (distinct : height u v≠0)
    (up : height u p≤(K:Int)*n*len u) (um : -((K:Int)*n*len u)≤height u p)
    (vp : height v p≤(K:Int)*n*len v) (vm : -((K:Int)*n*len v)≤height v p) :
    len p≤2*(K:Int)*n*n*n := by
  let B := (K:Int)*n
  have B0 : 0≤B := Int.mul_nonneg (by omega) (by omega)
  have up' : height u p≤B*len u := up
  have um' : -(B*len u)≤height u p := um
  have vp' : height v p≤B*len v := vp
  have vm' : -(B*len v)≤height v p := vm
  have up2 := Int.mul_le_mul_of_nonneg_right up' (by omega : 0≤len v)
  have um2 := Int.mul_le_mul_of_nonneg_right um' (by omega : 0≤len v)
  have vp2 := Int.mul_le_mul_of_nonneg_right vp' (by omega : 0≤len u)
  have vm2 := Int.mul_le_mul_of_nonneg_right vm' (by omega : 0≤len u)
  have M := Int.mul_le_mul un vn (by omega : 0≤len v) (by omega : 0≤(n:Int))
  have M2 := Int.mul_le_mul_of_nonneg_left M B0
  simp only [Int.neg_mul,Int.mul_assoc] at um2 vm2 up2 vp2
  rw [Int.mul_comm (len v) (len u)] at vp2 vm2
  have D := det_height_identity u v p
  have upper : height u v*len p≤2*(B*((n:Int)*n)) := by omega
  have lower : -(2*(B*((n:Int)*n)))≤height u v*len p := by omega
  have goalEq : 2*(B*((n:Int)*n))=2*(K:Int)*n*n*n := by simp only [B,Int.mul_assoc]
  rw [←goalEq]
  by_cases hp : 0<height u v
  · have e := Int.mul_le_mul_of_nonneg_right (show 1≤height u v by omega) pl
    rw [Int.one_mul] at e
    omega
  · have e := Int.mul_le_mul_of_nonneg_right (show 1≤-height u v by omega) pl
    rw [Int.one_mul,Int.neg_mul] at e
    omega

/-- A nearby representative grown to a cubic threshold stays strictly
outside a distinct actual violating support ray. The orientation sign is
explicit and is ±1, and the calculation keeps the exact integer height. -/
theorem near_exterior_guard (u v p : V) (n K : Nat) (sgn : Int)
    (sgnUnit : sgn=1 ∨ sgn= -1)
    (ul : 0<len u) (un : len u≤n) (vl : 0<len v) (vn : len v≤n)
    (strict : 1≤sgn*height v u)
    (up : height u p≤(K:Int)*n*len u) (um : -((K:Int)*n*len u)≤height u p)
    (large : ((K:Int)+1)*n*n*n<len p) :
    (n:Int)*len v < sgn*height v p := by
  let B := (K:Int)*n
  have B0 : 0≤B := Int.mul_nonneg (by omega) (by omega)
  have pl : 0≤len p := by
    have kn := Int.mul_nonneg (show 0≤(K:Int)+1 by omega) (show 0≤(n:Int) by omega)
    have pn := Int.mul_nonneg (Int.mul_nonneg kn (show 0≤(n:Int) by omega)) (show 0≤(n:Int) by omega)
    omega
  have prod := Int.mul_le_mul un vn (by omega : 0≤len v) (by omega : 0≤(n:Int))
  have price := Int.mul_le_mul_of_nonneg_left prod (show 0≤B+(n:Int) by omega)
  rw [Int.add_mul,Int.add_mul] at price
  have pbig := Int.mul_le_mul_of_nonneg_right strict pl
  rw [Int.one_mul] at pbig
  have up' : height u p≤B*len u := up
  have um' : -(B*len u)≤height u p := um
  have signBound : -(B*len u)≤sgn*height u p := by
    rcases sgnUnit with h | h
    · rw [h,Int.one_mul]; exact um'
    · rw [h,Int.neg_one_mul]; omega
  have H := Int.mul_le_mul_of_nonneg_right signBound (by omega : 0≤len v)
  rw [Int.neg_mul,Int.mul_assoc] at H
  have id := det_height_identity v u p
  have signed := congrArg (fun z : Int => sgn*z) id
  change sgn*(height v p*len u-height u p*len v)=sgn*(height v u*len p) at signed
  rw [Int.mul_sub,←Int.mul_assoc,←Int.mul_assoc,←Int.mul_assoc] at signed
  have large' : B*((n:Int)*n)+(n:Int)*((n:Int)*n)<len p := by
    have e : ((K:Int)+1)*n*n*n=B*((n:Int)*n)+(n:Int)*((n:Int)*n) := by
      simp only [B,Int.add_mul,Int.one_mul,Int.mul_assoc]
    rwa [←e]
  have lower : B*(len u*len v)+(n:Int)*(len u*len v)<len p := by omega
  have e : sgn*height v p*len u > ((n:Int)*len v)*len u := by
    have eqR : ((n:Int)*len v)*len u=(n:Int)*(len u*len v) := by
      rw [Int.mul_assoc,Int.mul_comm (len v) (len u)]
    rw [eqR]
    omega
  exact Int.lt_of_mul_lt_mul_right e (by omega)

/-- Trim a scaled coordinate in a lattice-parallel direction, exactly into
one period width above the threshold, without negative deletion. -/
theorem trim_scaled (A D e H : Int) (D0 : 0<D) (e0 : 0<e) (above : H*D≤A) :
    ∃ k : Int, 0≤k ∧ H*D≤A-k*(e*D) ∧ A-k*(e*D)<(H+e)*D := by
  let q := e*D
  let k := (A-H*D)/q
  have qp : 0<q := Int.mul_pos e0 D0
  let r := (A-H*D)%q
  have r0 : 0≤r := Int.emod_nonneg _ (by omega)
  have rh : r<q := Int.emod_lt_of_pos _ qp
  have eq : r+k*q=A-H*D := Int.emod_add_ediv' _ _
  have k0 : 0≤k := Int.ediv_nonneg (by omega) (by omega)
  refine ⟨k,k0,?_,?_⟩
  · change H*D≤A-k*q
    omega
  · rw [Int.add_mul]
    change A-k*q<H*D+q
    omega

/-- Add a nonnegative integral number of actual a-turns to a signed
coordinate of a short representative. It satisfies both the congruence
and a minimum threshold, with either one period of growth or a point
within one period of the threshold. -/
theorem lift_scaled (Ar D e H t : Int)
    (D0 : 0<D) (e0 : 0<e) :
    ∃ k : Int, 0≤k ∧ H*D≤Ar+k*D ∧ e∣(t-k) ∧
     (Ar+k*D<(H+e)*D ∨ k<e) := by
  let r := t%e
  have r0 : 0≤r := Int.emod_nonneg _ (by omega)
  have re : r<e := Int.emod_lt_of_pos _ e0
  have rte : e∣t-r := Int.dvd_sub_of_emod_eq rfl
  let base := Ar+r*D
  by_cases enough : H*D≤base
  · exact ⟨r,r0,enough,rte,Or.inr re⟩
  · let q := e*D
    have qp : 0<q := Int.mul_pos e0 D0
    let diff := H*D-base
    let j := (diff+q-1)/q
    let rem := (diff+q-1)%q
    have rZ : 0≤rem := Int.emod_nonneg _ (by omega)
    have rq : rem<q := Int.emod_lt_of_pos _ qp
    have dj : 0≤j := Int.ediv_nonneg (by omega) (by omega)
    have eucl : rem+j*q=diff+q-1 := Int.emod_add_ediv' _ _
    let k := r+j*e
    have k0 : 0≤k := by
      have m := Int.mul_nonneg dj (by omega : 0≤e)
      dsimp only [k]; omega
    have eq : Ar+k*D=base+j*q := by simp only [k,q,base,Int.add_mul,Int.mul_assoc]; omega
    have dsub : e∣t-k := by
      have h := Int.dvd_sub rte (Int.dvd_mul_left j e)
      have ee : t-r-j*e=t-k := by dsimp only [k]; omega
      rwa [ee] at h
    refine ⟨k,k0,?_,dsub,Or.inl ?_⟩
    · rw [eq]
      have DF : diff=H*D-base := rfl
      omega
    · rw [eq,Int.add_mul]
      change base+j*q<H*D+q
      have DF : diff=H*D-base := rfl
      omega

end ILR.G2Jan01.Fiber

#print axioms ILR.G2Jan01.Fiber.two_near_length_bound
#print axioms ILR.G2Jan01.Fiber.near_exterior_guard
#print axioms ILR.G2Jan01.Fiber.trim_scaled
#print axioms ILR.G2Jan01.Fiber.lift_scaled
