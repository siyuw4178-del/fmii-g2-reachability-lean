import G2Jan01PackingOne
import G2Jan01SparseThetaCover

/-!
Saturation at three offset lines for the sparse construction. The first pair
of lemmas proves the true nonnegative Cramer coefficients. The path theorem
uses actual walks (including the input color and fixed source), actual closed
turns, and the explicit suffix via the base. It does not posit a black-box
reachability oracle or assert generation of those data by every graph.
-/
namespace ILR.G2Jan01.Sparse

private theorem ge_of_pos_product {q x : Int} (qp : 0<q) (h : 0≤q*x) : 0≤x := by
  by_cases h0 : 0≤x
  · exact h0
  · have lt := Int.mul_lt_mul_of_pos_left (show x<0 by omega) qp
    rw [Int.mul_zero] at lt
    omega

/-- A budget allowing two additional red positions above the diagonal
covers all of the three distinct clock lines in the sparse construction. -/
theorem offset_cramer_int {a b r q j d cR cB : Int}
    (ha : 2≤a) (rb : 2*r≤b) (r0 : 0≤r) (qp : 0<q) (det : q=a*b-r)
    (d0 : 0≤d) (d2 : d≤2) (cR0 : 0≤cR) (cB0 : 0≤cB)
    (hR : 2*cR≤j) (hB : 2*cB+4≤j)
    (phase : q ∣ a*(j-cB)-(j+d-cR)) :
    ∃ k l : Int, 0≤k ∧ 0≤l ∧ j+d=cR+k*a+l*r ∧ j=cB+k+l*b := by
  obtain ⟨l,hl⟩ := phase
  let k := j-cB-l*b
  have Hb : j-cB = k+l*b := by dsimp [k]; omega
  have Hr : j+d-cR = k*a+l*r := by
    have H := congrArg (fun z : Int => a*z) Hb
    change a*(j-cB)=a*(k+l*b) at H
    rw [det,Int.sub_mul] at hl
    simp only [Int.mul_add,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at H hl ⊢
    omega
  have b0 : 0≤b := by omega
  have j0 : 0≤j := by omega
  have lN : q*l=(a-1)*j-a*cB+cR-d := by
    simp only [Int.mul_sub,Int.sub_mul,Int.one_mul] at hl ⊢
    omega
  have kN : q*k=(b-r)*j+b*d-b*cR+r*cB := by
    have h1 := congrArg (fun z : Int => b*z) Hr
    have h2 := congrArg (fun z : Int => r*z) Hb
    change b*(j+d-cR)=b*(k*a+l*r) at h1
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
  have hKD := Int.mul_nonneg b0 d0
  have eL1 : 2*(a-1)*j=2*((a-1)*j) := Int.mul_assoc ..
  have eL2 : a*(2*cB+4)=2*(a*cB)+a*4 := by
    rw [Int.mul_add,Int.mul_left_comm a 2 cB]
  have eK1 : 2*(b-r)*j=2*((b-r)*j) := Int.mul_assoc ..
  have eK2 : b*(2*cR)=2*(b*cR) := Int.mul_left_comm ..
  rw [eL1] at hL1
  rw [eL2] at hL2
  rw [eK1] at hK1
  rw [eK2] at hK2
  have bf : a*4=4*a := Int.mul_comm _ _
  exact ⟨k,l,ge_of_pos_product qp (by omega),ge_of_pos_product qp (by omega),by omega,by omega⟩

theorem offset_cramer_nat {a b r q j d cR cB : Nat}
    (ha : 2≤a) (rb : 2*r≤b) (qp : 0<q) (det : q+r=a*b)
    (d2 : d≤2) (hR : 2*cR≤j) (hB : 2*cB+4≤j)
    (phase : (q:Int) ∣ (a:Int)*((j:Int)-cB)-((j:Int)+d-cR)) :
    ∃ k l : Nat, j+d=cR+k*a+l*r ∧ j=cB+k+l*b := by
  have detZ : (q:Int)=(a:Int)*b-r := by
    have D := congrArg Int.ofNat det
    simp only [Int.ofNat_add,Int.ofNat_mul] at D
    omega
  obtain ⟨k,l,k0,l0,hk,hl⟩ := offset_cramer_int
    (a:=(a:Int)) (b:=(b:Int)) (r:=(r:Int)) (q:=(q:Int)) (j:=(j:Int)) (d:=(d:Int))
    (cR:=(cR:Int)) (cB:=(cB:Int)) (by omega) (by omega) (by omega) (by omega)
    detZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) phase
  refine ⟨k.toNat,l.toNat,Int.ofNat_inj.mp ?_,Int.ofNat_inj.mp ?_⟩
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.toNat_of_nonneg l0] using hk
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.toNat_of_nonneg l0] using hl

def repeated (p : List (Step n)) : Nat → List (Step n)
  | 0 => []
  | k+1 => p ++ repeated p k

theorem repeat_trace {G : Graph n} {x : Fin n} {p : List (Step n)}
    (h : Trace G x p x) (k : Nat) : Trace G x (repeated p k) x := by
  induction k with
  | zero => exact Trace.nil _
  | succ k ih => exact h.append ih

theorem repeat_red (p : List (Step n)) (k : Nat) :
    redCount (repeated p k) = k * redCount p := by
  induction k with
  | zero => simp [repeated,redCount]
  | succ k ih =>
    simp [repeated,ih,Nat.succ_mul,Nat.add_comm]

theorem repeat_blue (p : List (Step n)) (k : Nat) :
    blueCount (repeated p k) = k * blueCount p := by
  induction k with
  | zero => simp [repeated,blueCount]
  | succ k ih =>
    simp [repeated,ih,Nat.succ_mul,Nat.add_comm]

/-- Conditional only on explicit old-model physical paths and genuine loop
witnesses. The phase test plus the paid length then yields a true inputSet hit,
without assuming a result about unrelated endpoints or costs. -/
theorem paid_three_line_trace {G : Graph n} {U : InputSupport n}
    {e o w : Fin n} {c : Bool} {p s turnR turnB : List (Step n)}
    {a b r q j d H : Nat}
    (entryHit : entry U c e = true)
    (pre : Trace G e p o) (suf : Trace G o s w)
    (hR : Trace G o turnR o) (hB : Trace G o turnB o)
    (rR : redCount turnR=a) (bR : blueCount turnR=1)
    (rB : redCount turnB=r) (bB : blueCount turnB=b)
    (a2 : 2≤a) (twoR : 2*r≤b) (qpos : 0<q) (det : q+r=a*b)
    (d2 : d≤2) (paid : p.length+s.length+1≤1+2*H) (late : 4*H+8<j)
    (phase : (q:Int) ∣ (a:Int)*((j:Int)-totalBlue c (p++s))-
      ((j:Int)+d-totalRed c (p++s))) :
    inputSet G U (j+d) j w = true := by
  have pc := total_counts_length c (p++s)
  rw [List.length_append] at pc
  obtain ⟨k,l,red,blue⟩ := offset_cramer_nat a2 twoR qpos det d2 (by omega) (by omega) phase
  let full := p ++ repeated turnR k ++ repeated turnB l ++ s
  have fullWalk : Trace G e full w :=
    ((pre.append (repeat_trace hR k)).append (repeat_trace hB l)).append suf
  apply (inputSet_iff_physical_trace G U (j+d) j w).mpr
  refine ⟨c,e,full,entryHit,fullWalk,?_,?_⟩
  · simp only [full,totalRed,redCount_append,repeat_red,rR,rB] at red ⊢
    omega
  · simp only [full,totalBlue,blueCount_append,repeat_blue,bR,bB,Nat.mul_one] at blue ⊢
    omega

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.offset_cramer_int
#print axioms ILR.G2Jan01.Sparse.offset_cramer_nat
#print axioms ILR.G2Jan01.Sparse.repeat_trace
#print axioms ILR.G2Jan01.Sparse.paid_three_line_trace
