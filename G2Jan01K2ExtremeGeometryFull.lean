import G2Jan01K2ExtremeAssembly

namespace ILR.G2Jan01.Fiber

/-- W2b §4: a genuinely distinct direction v at or past the inward
neighbor d has its normalized a-height at least the adjacent value. -/
theorem extreme_neighbor_gap (a d v : V)
    (al : 0<len a)
    (dv : 0≤height d v) :
    height a d*len v≤height a v*len d := by
  have eq := det_height_identity d v a
  rw [height_antisymm d a,height_antisymm v a,Int.neg_mul,Int.neg_mul] at eq
  have nonneg := Int.mul_nonneg dv (show 0≤len a by omega)
  omega

theorem parallel_preserves_height {a b p q : V}
    (bp : 0<len b) (parallel : height a b=0)
    (same : height b p=height b q) : height a p=height a q := by
  have ep := det_height_identity a b p
  have eq := det_height_identity a b q
  rw [parallel,Int.zero_mul] at ep eq
  rw [same] at ep
  have equal : height a p*len b=height a q*len b := by omega
  exact Int.eq_of_mul_eq_mul_right (by omega : len b≠0) equal

/-- A supercubic true target with bounded extreme-height coefficient is
strictly outside each actual distinct inward normal. Absolute determinant
orientation is explicit; no assumption about the sign of the target's
height relative to a is needed. -/
theorem extreme_exterior_large (a d v p : V) (n B : Nat)
    (al : 0<len a) (an : len a≤n) (dl : 0<len d) (dn : len d≤n)
    (vl : 0<len v)
    (pos : 0<height a d) (gap : height a d*len v≤height a v*len d)
    (beta : height a p≤(B:Int)*((n:Int)*n)*height a d)
    (big : ((B:Int)+1)*n*n*n<len p) :
    (n:Int)*len v< -height v p := by
  let D := height a d
  let N := (n:Int)*n
  let A := len a
  let C := len d
  let V := len v
  let P := len p
  have n0 : 0≤(n:Int) := by omega
  have n2 : 0≤N := Int.mul_nonneg n0 n0
  have D1 : 1≤D := by omega
  have A0 : 0≤A := by omega
  have C0 : 0≤C := by omega
  have V0 : 0≤V := by omega
  have P0 : 0≤P := by
    have b := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (show 0≤(B:Int)+1 by omega) n0) n0) n0
    change ((B:Int)+1)*n*n*n<P at big
    omega
  have h := det_height_identity a v p
  rw [show len v=V from rfl,show len a=A from rfl,show len p=P from rfl] at h
  have hm := congrArg (fun x : Int => x*C) h
  change (height a p*V-height v p*A)*C=(height a v*P)*C at hm
  rw [Int.sub_mul] at hm
  have ce : height a v*P*C=height a v*C*P := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have hm' : height a p*V*C-height v p*(A*C)=height a v*C*P := by
    rw [←Int.mul_assoc (height v p) A C,←ce]
    exact hm
  have gapP : D*V*P≤height a v*C*P := Int.mul_le_mul_of_nonneg_right gap P0
  have Hbound : height a p*V*C≤((B:Int)*N*D)*V*C := by
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right beta V0) C0
  have hC := Int.mul_le_mul_of_nonneg_left dn (show 0≤(B:Int)*N*D*V by
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) n2) (by omega)) V0)
  change (B:Int)*N*D*V*C≤(B:Int)*N*D*V*n at hC
  have shortCost : ((B:Int)*N*D)*V*C≤(B:Int)*N*(n:Int)*(D*V) := by
    have eq : (B:Int)*N*D*V*n=(B:Int)*N*(n:Int)*(D*V) := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    rw [←eq]
    exact hC
  have plusCost : (B:Int)*N*(n:Int)*(D*V)+(N*(n:Int))*D*V=(((B:Int)+1)*n*n*n)*(D*V) := by
    simp only [N,Int.add_mul,Int.one_mul,Int.mul_assoc]
  have bigm := Int.mul_lt_mul_of_pos_right big (Int.mul_pos pos vl)
  change (((B:Int)+1)*n*n*n)*(D*V)<P*(D*V) at bigm
  rw [←plusCost,Int.mul_comm P (D*V)] at bigm
  have z : N*(n:Int)*V≤N*(n:Int)*D*V := by
    have zz := Int.mul_le_mul_of_nonneg_left D1 (Int.mul_nonneg n2 n0)
    rw [Int.mul_one] at zz
    exact Int.mul_le_mul_of_nonneg_right zz V0
  have maxAC : A*C≤N := Int.mul_le_mul an dn C0 n0
  have maxAC' := Int.mul_le_mul_of_nonneg_left maxAC (Int.mul_nonneg n0 V0)
  have reord : (n:Int)*V*N=N*(n:Int)*V := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have maxAC'' : (n:Int)*V*(A*C)≤N*(n:Int)*V := by rw [←reord]; exact maxAC'
  have gain : (n:Int)*V*(A*C)< -height v p*(A*C) := by
    rw [Int.neg_mul]
    omega
  exact Int.lt_of_mul_lt_mul_right gain (Int.mul_nonneg A0 C0)

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.extreme_neighbor_gap
#print axioms ILR.G2Jan01.Fiber.parallel_preserves_height
#print axioms ILR.G2Jan01.Fiber.extreme_exterior_large
