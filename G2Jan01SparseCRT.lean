import G2Jan01SparseFullGraph
import G2Jan01K2ActualLattice

/-! Independent CRT for the actual list of theta moduli and clock slopes.
Bézout, product divisibility, and the bounded translate are all proved,
so the simultaneous clock witnesses are not an external CRT oracle. -/
namespace ILR.G2Jan01.Sparse

def thetaPeriod : List ThetaSpec → Nat
  | [] => 1
  | S::As => S.q*thetaPeriod As
def PairwiseCoprime (As : List ThetaSpec) : Prop :=
  As.Pairwise (fun S U => Nat.gcd S.q U.q=1)
def SlopesInvertible (As : List ThetaSpec) : Prop :=
  ∀ S∈As, Nat.gcd S.q S.slope=1

private theorem scale_dvd {q x : Int} (h : q∣x) (k : Int) : q∣k*x := by
  obtain ⟨v,hv⟩ := h
  exact ⟨k*v,by rw [hv,Int.mul_left_comm]⟩

theorem theta_period_pos (As : List ThetaSpec) : 0<thetaPeriod As := by
  induction As with
  | nil => decide
  | cons S As ih =>
    exact Nat.mul_pos (spec_q_pos S) ih

theorem mod_div_period (As : List ThetaSpec) (S : ThetaSpec) (mem : S∈As) :
    (S.q:Int)∣(thetaPeriod As:Int) := by
  induction As with
  | nil => simp at mem
  | cons A As ih =>
    change (S.q:Int)∣((A.q*thetaPeriod As:Nat):Int)
    rw [Int.ofNat_mul]
    rcases List.mem_cons.mp mem with eq | rest
    · subst S; exact Int.dvd_mul_right _ _
    · exact scale_dvd (ih rest) _

private theorem gcd_theta_period_one (q : Nat) (As : List ThetaSpec)
    (hc : ∀ S∈As, Nat.gcd q S.q=1) : Nat.gcd q (thetaPeriod As)=1 := by
  induction As with
  | nil => simp [thetaPeriod]
  | cons S As ih =>
    have hS := hc S (by simp)
    have hT := ih (fun A h => hc A (List.mem_cons_of_mem _ h))
    have div := Nat.gcd_mul_dvd_mul_gcd q S.q (thetaPeriod As)
    rw [hS,hT] at div
    change Nat.gcd q (S.q*thetaPeriod As)=1
    exact Nat.dvd_one.mp (by simpa using div)

private theorem bezout_one (q m : Nat) (cop : Nat.gcd q m=1) :
    ∃ A B : Int, A*(q:Int)+B*(m:Int)=1 := by
  obtain ⟨A,B,e⟩ := nat_gcd_bezout q m
  rw [cop] at e
  exact ⟨A,B,e.symm⟩

/-- Combining residues genuinely preserves both partial systems. -/
private theorem blend_divides {q M x y A B : Int}
    (bez : A*q+B*M=1) :
    q ∣ ((x+(B*M)*(y-x))-y) :=
  ⟨A*(x-y),by
    have h : 1-B*M=A*q := by omega
    have e : x+(B*M)*(y-x)-y=(1-B*M)*(x-y) := by
      simp only [Int.mul_sub,Int.sub_mul,Int.one_mul]
      omega
    rw [e,h,Int.mul_comm A q,Int.mul_assoc]⟩

/-- Simultaneous solution of the exact linear residues for actual theta
labels, before the bounded translate is selected. -/
theorem theta_crt_integer (As : List ThetaSpec) (cop : PairwiseCoprime As)
    (inv : SlopesInvertible As) (d : Int) :
    ∃ x : Int, ∀ S∈As, (S.q:Int)∣(S.slope:Int)*x-d := by
  induction As with
  | nil => exact ⟨0,by intro S h; simp at h⟩
  | cons S As ih =>
    obtain ⟨hS,hT⟩ := List.pairwise_cons.mp cop
    have hs := inv S (by simp)
    obtain ⟨x,hx⟩ := ih hT (fun A h => inv A (List.mem_cons_of_mem _ h))
    let M := thetaPeriod As
    obtain ⟨A,B,bm⟩ := bezout_one S.q M (gcd_theta_period_one S.q As hS)
    obtain ⟨C,D,bs⟩ := bezout_one S.q S.slope hs
    let y := D*d
    let z := x+(B*(M:Int))*(y-x)
    refine ⟨z,?_⟩
    intro U mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst U
      have z_y : (S.q:Int)∣z-y := blend_divides bm
      have sy : (S.q:Int)∣(S.slope:Int)*y-d := by
        refine ⟨-C*d,?_⟩
        have w : (S.slope:Int)*D-1= -C*(S.q:Int) := by
          rw [Int.mul_comm (S.slope:Int) D,Int.neg_mul]
          omega
        calc
          (S.slope:Int)*y-d = ((S.slope:Int)*D-1)*d := by simp [y,Int.sub_mul,Int.mul_assoc]
          _ = (S.q:Int)*(-C*d) := by rw [w,Int.mul_comm (-C) (S.q:Int),Int.mul_assoc]
      have sum := Int.dvd_add sy (scale_dvd z_y (S.slope:Int))
      have e : (S.slope:Int)*y-d+(S.slope:Int)*(z-y)=(S.slope:Int)*z-d := by rw [Int.mul_sub]; omega
      rwa [e] at sum
    · have haveM := mod_div_period As U rest
      have delta : (U.q:Int)∣z-x := by
        change (U.q:Int)∣(x+(B*(M:Int))*(y-x))-x
        have e : (x+(B*(M:Int))*(y-x))-x=(y-x)*(B*(M:Int)) := by rw [Int.mul_comm (B*(M:Int)) (y-x)]; omega
        rw [e]
        exact scale_dvd (scale_dvd haveM B) (y-x)
      have sum := Int.dvd_add (hx U rest) (scale_dvd delta (U.slope:Int))
      have e : (U.slope:Int)*x-d+(U.slope:Int)*(z-x)=(U.slope:Int)*z-d := by rw [Int.mul_sub]; omega
      rwa [e] at sum

theorem theta_crt_bounded (As : List ThetaSpec) (cop : PairwiseCoprime As)
    (inv : SlopesInvertible As) (T d : Nat) :
    ∃ j : Nat, T<j ∧ j≤T+thetaPeriod As ∧
      ∀ S∈As, (S.q:Int)∣(S.slope:Int)*j-d := by
  obtain ⟨x,hx⟩ := theta_crt_integer As cop inv d
  let P := thetaPeriod As
  have pp : 0<P := theta_period_pos As
  let y : Int := x-((T+1:Nat):Int)
  let r := y%(P:Int)
  have r0 : 0≤r := Int.emod_nonneg _ (by omega)
  have rp : r<(P:Int) := Int.emod_lt_of_pos _ (by omega)
  let j := T+1+r.toNat
  have rcast : (r.toNat:Int)=r := Int.toNat_of_nonneg r0
  have je : (j:Int)=(T:Int)+1+r := by
    dsimp [j]
    simp only [Int.ofNat_add,rcast,Int.ofNat_one]
  have div : (P:Int)∣(j:Int)-x := by
    refine ⟨-(y/(P:Int)),?_⟩
    have e := Int.emod_add_ediv y (P:Int)
    change r+(P:Int)*(y/(P:Int))=y at e
    have ye : y=x-((T+1:Nat):Int) := rfl
    rw [Int.ofNat_add,Int.ofNat_one] at ye
    rw [Int.mul_neg]
    omega
  refine ⟨j,by dsimp [j]; omega,by change j≤T+P; dsimp [j]; omega,?_⟩
  intro S mem
  obtain ⟨k,hk⟩ := div
  obtain ⟨l,hl⟩ := mod_div_period As S mem
  have chain : (S.q:Int)∣(j:Int)-x := by
    refine ⟨l*k,?_⟩
    change (P:Int)=(S.q:Int)*l at hl
    rw [hk,hl,Int.mul_assoc]
  have sum := Int.dvd_add (hx S mem) (scale_dvd chain (S.slope:Int))
  have e : (S.slope:Int)*x-(d:Int)+(S.slope:Int)*((j:Int)-x) =
     (S.slope:Int)*j-d := by rw [Int.mul_sub]; omega
  rwa [e] at sum

/-- Cancel an invertible actual slope in the integer divisibility test. -/
theorem slope_cancel (S : ThetaSpec) (inv : Nat.gcd S.q S.slope=1)
    (j : Nat) (h : (S.q:Int)∣(S.slope:Int)*j) : (S.q:Int)∣(j:Int) := by
  obtain ⟨A,B,e⟩ := bezout_one S.q S.slope inv
  obtain ⟨k,hk⟩ := h
  refine ⟨A*j+B*k,?_⟩
  calc
    (j:Int) = (A*(S.q:Int)+B*(S.slope:Int))*j := by rw [e,Int.one_mul]
    _ = A*(S.q:Int)*j+B*((S.q:Int)*k) := by rw [Int.add_mul,Int.mul_assoc B,hk]
    _ = (S.q:Int)*(A*j+B*k) := by
      rw [Int.mul_add]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- Pairwise-coprime actual moduli each dividing the same value imply
divisibility by their full product. -/
theorem full_period_dvd (As : List ThetaSpec) (cop : PairwiseCoprime As)
    (x : Int) (all : ∀ S∈As, (S.q:Int)∣x) : (thetaPeriod As:Int)∣x := by
  induction As with
  | nil => exact ⟨x,by simp [thetaPeriod]⟩
  | cons S As ih =>
    obtain ⟨hS,hT⟩ := List.pairwise_cons.mp cop
    obtain ⟨k,hk⟩ := all S (by simp)
    obtain ⟨l,hl⟩ := ih hT (fun U mem => all U (List.mem_cons_of_mem _ mem))
    obtain ⟨A,B,e⟩ := bezout_one S.q (thetaPeriod As) (gcd_theta_period_one S.q As hS)
    refine ⟨A*l+B*k,?_⟩
    change x=((S.q*thetaPeriod As:Nat):Int)*(A*l+B*k)
    rw [Int.ofNat_mul]
    calc
      x = (A*(S.q:Int)+B*(thetaPeriod As:Int))*x := by rw [e,Int.one_mul]
      _ = A*(S.q:Int)*x+B*(thetaPeriod As:Int)*x := Int.add_mul ..
      _ = A*(S.q:Int)*((thetaPeriod As:Int)*l)+B*(thetaPeriod As:Int)*((S.q:Int)*k) := by
        have ea := congrArg (fun z : Int => A*(S.q:Int)*z) hl
        have eb := congrArg (fun z : Int => B*(thetaPeriod As:Int)*z) hk
        change A*(S.q:Int)*x=A*(S.q:Int)*((thetaPeriod As:Int)*l) at ea
        change B*(thetaPeriod As:Int)*x=B*(thetaPeriod As:Int)*((S.q:Int)*k) at eb
        rw [ea,eb]
      _ = (S.q:Int)*(thetaPeriod As:Int)*(A*l+B*k) := by
        rw [Int.mul_add]
        simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.theta_crt_bounded
#print axioms ILR.G2Jan01.Sparse.slope_cancel
#print axioms ILR.G2Jan01.Sparse.full_period_dvd
