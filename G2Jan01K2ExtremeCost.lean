import G2Jan01K2PolarPumps

/-! W2b's extreme-ray accounting: nonparallel real circuit costs,
integral batch restoration into the desired cubic window, and exact
old minus new multiplier. -/
namespace ILR.G2Jan01.Fiber

private theorem fee_cons (c : G) (cs : List G) :
    fee (c::cs)=c.1+c.2+fee cs := by
  simp [fee,parikhSum]
  omega

/-- The directional gap inequality is accumulated per actual circle
occurrence; it is not multiplied by the number of slope types. -/
theorem extreme_sum_cost (a d : G) (xs : List G)
    (gap : ∀ v∈xs,
      detN a d*((v.1:Int)+v.2)≤((d.1:Int)+d.2)*height (inc a) (inc v)) :
    detN a d*(fee xs:Int) ≤ ((d.1:Int)+d.2)*height (inc a) (mass xs) := by
  induction xs with
  | nil => simp [fee,parikhSum,mass,inc,height]
  | cons c cs ih =>
    have first := gap c (by simp)
    rw [Int.mul_add] at first
    have rem := ih (fun v h => gap v (List.mem_cons_of_mem _ h))
    have eq : c::cs=[c]++cs := rfl
    have pHeight : height (inc a) (mass (c::cs)) =
        height (inc a) (inc c)+height (inc a) (mass cs) := by
      rw [eq,mass_append,mass_single,height_add]
    rw [fee_cons,pHeight]
    simp only [Int.ofNat_add,Int.mul_add]
    omega

/-- If the original extreme-direction height has the stated 57 n² basis
bound and the short path has cost ≤ n, the total nonparallel circuit
length is ≤58n³. The local original graph gives the exact decomposition
height; the signed cone inequality is explicitly an input here. -/
theorem extreme_nonparallel_bound (a d : G) (xs : List G) (n : Nat)
    (p : 0<detN a d) (dn : d.1+d.2≤n)
    (gap : ∀ v∈xs, detN a d*((v.1:Int)+v.2)≤((d.1:Int)+d.2)*height (inc a) (inc v))
    (heightBudget : height (inc a) (mass xs)≤57*((n:Int)*n)*detN a d+(n:Int)*n) :
    fee xs≤58*n*n*n := by
  have e := extreme_sum_cost a d xs gap
  let D := detN a d
  let N2 := (n:Int)*n
  let L := (d.1:Int)+d.2
  have ln : L≤n := by dsimp [L]; omega
  have l0 : 0≤L := by dsimp [L]; omega
  have nn : 0≤N2 := Int.mul_nonneg (by omega) (by omega)
  have D1 : 1≤D := by omega
  have z := Int.mul_le_mul_of_nonneg_right D1 nn
  rw [Int.one_mul] at z
  have hBound : height (inc a) (mass xs)≤58*N2*D := by
    have c := heightBudget
    change height (inc a) (mass xs)≤57*N2*D+N2 at c
    rw [Int.mul_comm D N2] at z
    have eq : 58*N2*D=57*N2*D+N2*D := by
      rw [show (58:Int)=57+1 by decide,Int.add_mul,Int.one_mul,Int.add_mul]
    rw [eq]
    omega
  have cost1 : D*(fee xs:Int) ≤ L*(58*N2*D) :=
    Int.le_trans e (Int.mul_le_mul_of_nonneg_left hBound l0)
  have c0 : 0≤58*N2*D := Int.mul_nonneg (Int.mul_nonneg (by omega) nn) (by omega)
  have c2 := Int.mul_le_mul_of_nonneg_right ln c0
  have fin : (fee xs:Int)*D≤(58*N2*(n:Int))*D := by
    rw [Int.mul_comm (fee xs:Int) D]
    have b : (n:Int)*(58*N2*D)=(58*N2*(n:Int))*D := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    rw [←b]
    exact Int.le_trans cost1 c2
  have cmp := Int.le_of_mul_le_mul_right fin p
  apply Int.ofNat_le.mp
  simp only [Int.ofNat_mul,Int.mul_assoc]
  simpa [N2,Int.mul_assoc] using cmp

/-- Strict paid batch window. There is enough original deleted mass to
restore the threshold without reaching the old long point. -/
theorem restore_batch_window (X B T R : Nat)
    (xBefore : X≤T) (bpos : 0<B) (room : T+B<X+R*B) :
    ∃ k : Nat, k≤R ∧ T≤X+k*B ∧ X+k*B<T+B := by
  let d := T-X
  let k := (d+B-1)/B
  let rem := (d+B-1)%B
  have remB : rem<B := Nat.mod_lt _ bpos
  have e : rem+k*B=d+B-1 := by
    have qr := Nat.mod_add_div (d+B-1) B
    rw [Nat.mul_comm B ((d+B-1)/B)] at qr
    exact qr
  have kl : T≤X+k*B := by omega
  have kh : X+k*B<T+B := by omega
  have kr : k≤R := by
    by_cases yes : k≤R
    · exact yes
    · have b := Nat.mul_le_mul_right B (show R≤k by omega)
      omega
  exact ⟨k,kr,kl,kh⟩

/-- Original scalar mass minus the restored scalar mass is an exact positive
multiple of M; endpoint geometry never loses an entire primitive step. -/
theorem restored_parallel_delta (old keep del M k : Nat)
    (sum : old=keep+del) (mpos : 0<M) (div : M∣del) (fee : k*M≤del) :
    ∃ z : Nat, old=keep+k*M+z*M := by
  obtain ⟨u,eq⟩ := div
  have uk : k≤u := by
    rw [eq,Nat.mul_comm M u] at fee
    exact Nat.le_of_mul_le_mul_right fee mpos
  refine ⟨u-k,?_⟩
  have eu : u=k+(u-k) := by omega
  calc
    old = keep+u*M := by rw [sum,eq,Nat.mul_comm M u]
    _ = keep+(k+(u-k))*M := by rw [←eu]
    _ = keep+k*M+(u-k)*M := by rw [Nat.add_mul]; omega

end ILR.G2Jan01.Fiber

#print axioms ILR.G2Jan01.Fiber.extreme_sum_cost
#print axioms ILR.G2Jan01.Fiber.extreme_nonparallel_bound
#print axioms ILR.G2Jan01.Fiber.restore_batch_window
#print axioms ILR.G2Jan01.Fiber.restored_parallel_delta
