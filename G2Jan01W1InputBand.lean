import G2Jan01W1BothSigns

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton

theorem sum_det_injective (u : Fiber.G) (up : Primitive u) {a b i j : Nat}
    (len : a+b=i+j) (eq : detN u (a,b)=detN u (i,j)) : a=i ∧ b=j := by
  have L : (a:Int)+(b:Int)=(i:Int)+(j:Int) := by omega
  have B : (b:Int)-j= -((a:Int)-i) := by omega
  have E : (u.1:Int)*((b:Int)-j)-(u.2:Int)*((a:Int)-i)=0 := by
    simp only [detN,height,inc] at eq
    simp only [Int.mul_sub]
    omega
  rw [B,Int.mul_neg] at E
  have Z : ((u.1:Int)+(u.2:Int))*((a:Int)-i)=0 := by
    rw [Int.add_mul]
    omega
  have N : (u.1:Int)+(u.2:Int)≠0 := by
    have h := dirLen_pos up
    unfold dirLen at h
    omega
  have out := (mul_eq_zero.mp Z).resolve_left N
  omega

def inputHeight (u : Fiber.G) (c : Bool) : Int :=
    if c then -(u.2:Int) else (u.1:Int)

theorem input_height_exact (u : Fiber.G) (c : Bool) (p : List (Step n)) :
    detN u (totalRed c p,totalBlue c p)=detWalk u p+inputHeight u c := by
  cases c <;> simp [inputHeight,detN,height,inc,detWalk,circleVector,totalRed,totalBlue,Int.ofNat_add,Int.mul_add] <;> omega

def RouteHit (G : Graph n) (c : Bool) (x y : Fin n) (i j : Nat) : Prop :=
    ∃ p,Trace G x p y ∧ totalRed c p=i ∧ totalBlue c p=j

theorem routeHit_height_iff (G : Graph n) (u : Fiber.G) (up : Primitive u)
    (c : Bool) (x y : Fin n) (i j : Nat) (pos : 0 < i+j) :
    RouteHit G c x y i j↔HeightHit G u x y (i+j-1) (detN u (i,j)-inputHeight u c) := by
  constructor
  · rintro ⟨p,hp,rr,bb⟩
    have e := total_counts_length c p
    have h := input_height_exact u c p
    rw [rr,bb] at e h
    exact ⟨p,hp,by omega,by omega⟩
  · rintro ⟨p,hp,len,hh⟩
    have e := total_counts_length c p
    have h := input_height_exact u c p
    have sums : totalRed c p+totalBlue c p=i+j := by omega
    have eq : detN u (totalRed c p,totalBlue c p)=detN u (i,j) := by omega
    obtain ⟨rr,bb⟩ := sum_det_injective u up sums eq
    exact ⟨p,hp,rr,bb⟩

theorem pred_mod_same {a b P : Nat} (ap : 0<a) (bp : 0<b) (same : a%P=b%P) :
    (a-1)%P=(b-1)%P := by
  by_cases h : a≤b
  · obtain ⟨k,e⟩ := UPV2.enlargeSameResidue h same
    have e' : b-1=(a-1)+P*k := by omega
    rw [e',Nat.add_mul_mod_self_left]
  · obtain ⟨k,e⟩ := UPV2.enlargeSameResidue (show b≤a by omega) same.symm
    have e' : a-1=(b-1)+P*k := by omega
    rw [e',Nat.add_mul_mod_self_left]

def faceThreshold (n M : Nat) : Nat :=
    n*(M+n+2*n*n+1)+4*n*n+1

/-- Exact input-inclusive two-coordinate support along a real fixed route
after the uniform O(n^5) boundary threshold. Both face orientations, the
same real input colour, and actual original coordinates are preserved.
The common period is billed on the original full graph once. -/
theorem actual_route_input_band_stable (G : Graph n) (u : Fiber.G) (up : Primitive u)
    (du : dirLen u≤n) (seed : Fin n) (path : List (Step n))
    (face : NonnegativeCycles (routeGraph G seed path) u ∨
      (∀ x p,SimpleCycle (routeGraph G seed path) x p→detWalk u p≤0))
    (c : Bool) (x y : Fin n) (M i j a b : Nat)
    (lo : -(M:Int)≤detN u (i,j)) (hi : detN u (i,j)≤M)
    (equalHeight : detN u (i,j)=detN u (a,b))
    (li : faceThreshold n M≤ i+j) (lj : faceThreshold n M≤ a+b)
    (same : (i+j)%(directionBank (canonicalBank G u)*dirLen u)=
      (a+b)%(directionBank (canonicalBank G u)*dirLen u)) :
    RouteHit (routeGraph G seed path) c x y i j↔RouteHit (routeGraph G seed path) c x y a b := by
  let R := routeGraph G seed path
  have ip : 0 < i+j := by unfold faceThreshold at li; omega
  have ap : 0 < a+b := by unfold faceThreshold at lj; omega
  have L1 : n*(M+n+2*n*n+1)+4*n*n≤ i+j-1 := by unfold faceThreshold at li; omega
  have L2 : n*(M+n+2*n*n+1)+4*n*n≤ a+b-1 := by unfold faceThreshold at lj; omega
  have sm := pred_mod_same ip ap same
  have inputBound : -((n:Int))≤ inputHeight u c ∧ inputHeight u c≤(n:Int) := by
    have u1 : u.1≤n := by unfold dirLen at du; omega
    have u2 : u.2≤n := by unfold dirLen at du; omega
    cases c <;> simp [inputHeight] <;> omega
  have lo' : -((M+n:Nat):Int)≤detN u (i,j)-inputHeight u c := by simp only [Int.ofNat_add]; omega
  have hi' : detN u (i,j)-inputHeight u c≤((M+n:Nat):Int) := by simp only [Int.ofNat_add]; omega
  rw [routeHit_height_iff R u up c x y i j ip,routeHit_height_iff R u up c x y a b ap,←equalHeight]
  rcases face with pos|neg
  · exact actual_route_height_stable G u up du seed path pos x y _ (M+n) _ _ hi' L1 L2 sm
  · exact actual_route_height_stable_negative G u up du seed path neg x y _ (M+n) _ _ lo' L1 L2 sm

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_route_input_band_stable
#print axioms ILR.G2Jan01.W1.routeHit_height_iff
