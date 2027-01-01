import G2Jan01K2ExtremeBudgetBridge
import G2Jan01K2UsedSupport

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

/-- Full W2b §4 left extreme branch. From the ORIGINAL decomposition and
the actual neighboring cone direction, selects a real parallel circle and
proves the exact bounded-cost new original support. No assumption about
the opponent support or abstract lattice saturation is needed. -/
theorem cubic_left_extreme (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (a d : Fiber.G) (apos : 0<len (inc a)) (dpos : 0<len (inc d))
    (an : a.1+a.2≤n) (dn : d.1+d.2≤n) (pos : 0<detN a d)
    (oneSide : ∀ v c, SimpleCycle G v c → 0≤detN a (circleVector c))
    (neighbor : ∀ v c, SimpleCycle G v c → detN a (circleVector c)≠0 → 0≤detN d (circleVector c))
    (oldBound : detN a (totalRed color p,totalBlue color p)≤57*((n:Int)*n)*detN a d)
    (oldIso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (T : Nat) (Tn : n<T) (Tbig : 58*n*n*n<T)
    (oldLong : max (T+n*n) (6*n+59*n*n*n+n*n)<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤max (T+n*n) (6*n+59*n*n*n+n*n) ∧ IsPoint (inputSet G U i j) w := by
  obtain ⟨D⟩ := decompose tr
  have bud := filtered_nonparallel_budget G D color a d apos an dn pos neighbor oldBound
  have long : n+58*n*n*n<p.length+1 := by
    have count := total_counts_length color p
    have e : 59*n*n*n=58*n*n*n+n*n*n := by rw [show (59:Nat)=58+1 by decide,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    rw [e] at oldLong
    omega
  have equiv : ∀ C : Circle G, parallelTo a.1 a.2 C ↔ detN a (circleVector C.trace)=0 := by
    intro C
    change a.1*blueCount C.trace=a.2*redCount C.trace ↔ _
    simp only [detN,height,inc,circleVector]
    constructor
    · intro q
      have qq := congrArg (fun z : Nat => (z:Int)) q
      simp only [Int.ofNat_mul] at qq
      omega
    · intro q
      apply Int.ofNat_inj.mp
      simp only [Int.ofNat_mul]
      omega
  have sameFilter : (fun C : Circle G => !decide (parallelTo a.1 a.2 C))=(fun C=> !parallelFilter a C) := by
    funext C
    by_cases q : parallelTo a.1 a.2 C
    · have h := (equiv C).mp q
      simp only [parallelFilter,decide_eq_true q,decide_eq_true h]
    · have h : detN a (circleVector C.trace)≠0 := fun hh=>q ((equiv C).mpr hh)
      simp only [parallelFilter,decide_eq_false q,decide_eq_false h]
  have small : circleLengths (D.circles.filter (fun C=> !decide (parallelTo a.1 a.2 C)))≤58*n*n*n := by
    rw [sameFilter,circleLengths_eq]
    exact bud
  obtain ⟨anchor,mem,par⟩ := parallel_instance_exists D a.1 a.2 (58*n*n*n) small long
  let b := circleVector anchor.trace
  have par' : detN a b=0 := (equiv anchor).mp par
  have bp : 0<len (inc b) := cycleVector_pos anchor.simple
  have filt : parallelFilter (G:=G) a=parallelFilter (G:=G) b := funext (parallel_filter_equal a b apos bp par')
  have sameBud : let off := D.circles.filter (fun c=> !parallelFilter b c)
      rSum off+bSum off≤58*n*n*n := by rw [←filt]; exact bud
  have bSide : ∀ v c, SimpleCycle G v c → 0≤detN b (circleVector c) :=
    fun v c hc => parallel_extreme_sign a b (circleVector c) apos bp par' (oneSide v c hc)
  have al : len (inc a)≤(n:Int) := by simp [len,inc]; omega
  have dl : len (inc d)≤(n:Int) := by simp [len,inc]; omega
  have outside : ∀ i j : Nat, T≤i+j →
    detN b (i,j)=detN b (totalRed color p,totalBlue color p) →
    OutsideAt G anchor.trace i j := by
    intro i j larger eq v q sgn hq _ unit strict _
    let z := circleVector q
    let new : Fiber.G := (i,j)
    let old : Fiber.G := (totalRed color p,totalBlue color p)
    have zp : 0<len (inc z) := cycleVector_pos hq
    have aSign : 0≤detN a z := oneSide v q hq
    have bSign : 0≤detN b z := bSide v q hq
    have anti := height_antisymm (inc z) (inc b)
    change detN z b= -detN b z at anti
    have sgn' : sgn= -1 := by
      rcases unit with one|mone
      · rw [one,Int.one_mul] at strict
        change 0<detN z b at strict
        omega
      · exact mone
    have ne : detN a z≠0 := by
      intro zero
      have eid := det_height_identity (inc a) (inc b) (inc z)
      change detN a z*len (inc b)-detN b z*len (inc a)=detN a b*len (inc z) at eid
      rw [zero,par',Int.zero_mul,Int.zero_mul,Int.zero_sub] at eid
      have zz : detN b z*len (inc a)=0 := by omega
      rcases Int.mul_eq_zero.mp zz with q|q
      · rw [sgn',Int.neg_one_mul] at strict
        change 0< -detN z b at strict
        omega
      · omega
    have gg := extreme_neighbor_gap (inc a) (inc d) (inc z) apos (neighbor v q hq ne)
    have sameH : height (inc a) (inc new)=height (inc a) (inc old) :=
      parallel_preserves_height bp par' eq
    have heightB : height (inc a) (inc new)≤(57:Int)*((n:Int)*n)*height (inc a) (inc d) := by
      rw [sameH]
      exact oldBound
    have longNew : ((57:Int)+1)*n*n*n<len (inc new) := by
      have z' : (58:Int)*n*n*n<(T:Int) := by exact_mod_cast Tbig
      simp [new,len,inc]
      omega
    have high := extreme_exterior_large (inc a) (inc d) (inc z) (inc new) n 57 apos al dpos dl zp pos gg heightB longNew
    change (n:Int)*len (inc z)<sgn*detN z new
    rw [sgn',Int.neg_one_mul]
    exact high
  exact actual_extreme_from_short_skeleton G U pack u w p color hit D anchor mem bSide sameBud oldIso T Tn outside oldLong

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_left_extreme
