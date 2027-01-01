import G2Jan01W1SupportGuard
namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

/-- Far-only cells need length >n; the O(n⁵) boundary threshold is
required only when there is an actual narrow direction. This avoids
multiplying an O(n⁵) threshold by n in the zero-narrow sector. -/
def SafeLength (G : Graph n) (M : Nat) (p : Fiber.G) : Prop :=
    n<dirLen p ∧ ∀ u,ActualDirection G u→Near M u p→faceThreshold n M≤dirLen p
theorem guarded_hit_transfer_general (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (p q : Fiber.G) (guard : Guard G (deepThreshold n) p q)
    (shift : CommonShift G (minus (inc q) (inc p)))
    (lp : SafeLength G (deepThreshold n) p)
    (lq : SafeLength G (deepThreshold n) q)
    (U : InputSupport n) (y : Fin n) (hit : inputSet G U p.1 p.2 y=true) :
    inputSet G U q.1 q.2 y=true := by
  obtain ⟨c,x,old,inputHit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U _ _ y).mp hit
  let R := routeGraph G x old
  have tR := routeGraph_trace tr
  have lenp : dirLen p=old.length+1 := by
    have e := total_counts_length c old
    rw [rr,bb] at e
    exact e
  classical
  by_cases has : ∃ x p,SimpleCycle R x p
  · obtain ⟨C,D,u,v,a,b,ua,va,ap,bp,c1,c2,d1,d2,side⟩ := route_extreme_circles G x old has
    have Mge : (n:Int)*n≤(deepThreshold n:Int) := by
      have np : 0<n := Fin.pos x
      have n2 : n*n≤n*n*n*n := by
        have h1 := Nat.mul_le_mul_left (n*n) np
        have h2 := Nat.mul_le_mul_left (n*n*n) np
        simp only [Nat.mul_one] at h1 h2
        exact h1.trans h2
      have n6 : n*n*n*n≤6*n*n*n*n := by
        have e : 6*n*n*n*n=6*(n*n*n*n) := by ring
        rw [e]
        simpa using Nat.mul_le_mul_right (n*n*n*n) (show 1≤6 by decide)
      exact Int.ofNat_le.mpr (n2.trans (n6.trans (by unfold deepThreshold; omega)))
    have low : -((n:Int)*n)≤detN u p := by
      have h := actual_input_height_lower ua.2.1 (fun x p h=>(side x p h).1) tR c
      rwa [rr,bb] at h
    have high : detN v p≤(n:Int)*n := by
      have h := actual_input_height_upper va.2.1 (fun x p h=>(side x p h).2) tR c
      rwa [rr,bb] at h
    have finish (r : Fiber.G) (real : ActualDirection G r)
        (face : NonnegativeCycles R r∨(∀ x p,SimpleCycle R x p→detWalk r p≤0))
        (near : Near (deepThreshold n) r p) :
        inputSet G U q.1 q.2 y=true := by
      obtain ⟨eq,cong⟩ := guard_near guard real near
      have nearQ : Near (deepThreshold n) r q := by rw [Near,←eq]; exact near
      have h := actual_route_input_band_stable G r real.1 real.2.1 x old face c x y
        (deepThreshold n) p.1 p.2 q.1 q.2 near.1 near.2 eq (lp.2 r real near) (lq.2 r real nearQ) cong
      obtain ⟨path,ht,r,b⟩ := h.mp ⟨old,tR,rr,bb⟩
      exact (inputSet_iff_physical_trace G U _ _ y).mpr
        ⟨c,x,path,inputHit,subgraph_trace (routeGraph_sub G x old) ht,r,b⟩
    by_cases nearU : Near (deepThreshold n) u p
    · exact finish u ua (Or.inl (fun x p h=>(side x p h).1)) nearU
    by_cases nearV : Near (deepThreshold n) v p
    · exact finish v va (Or.inr (fun x p h=>(side x p h).2)) nearV
    have left : (deepThreshold n:Int)<detN u p := by
      by_contra h
      exact nearU ⟨by omega,by omega⟩
    have right : detN v p< -(deepThreshold n:Int) := by
      by_contra h
      exact nearV ⟨by omega,by omega⟩
    have qa := guard_positive guard ua left
    have qb := guard_negative guard va right
    have dist : u≠v := fun h=>by rw [h] at left; omega
    have nd : detN u v≠0 := fun z=>dist (primitive_parallel_eq ua.1 va.1 z)
    have ex := (side D.root D.trace D.simple).1
    change 0≤detN u (circleVector D.trace) at ex
    rw [scale_det_right d1 d2] at ex
    have dv : 0<detN u v := by
      by_contra h
      have e := Int.mul_neg_of_pos_of_neg (show 0<(b:Int) by omega) (show detN u v<0 by omega)
      omega
    have independent : 0<detN (circleVector C.trace) (circleVector D.trace) := by
      rw [scale_det_left c1 c2,scale_det_right d1 d2]
      exact Int.mul_pos (by omega) (Int.mul_pos (by omega) dv)
    have shiftR := common_shift_route A k pack tr C D (by omega) shift
    have sr : minus (inc q) (inputVec c old)∈Gamma R Finset.univ := by
      unfold inputVec
      rwa [rr,bb]
    have la : (deepThreshold n:Int)≤detN (circleVector C.trace) q := by
      rw [scale_det_left c1 c2]
      have e := Int.mul_le_mul_of_nonneg_right (show 1≤(a:Int) by omega)
        (show 0≤detN u q by omega)
      rw [Int.one_mul] at e
      omega
    have lb : (deepThreshold n:Int)≤detN q (circleVector D.trace) := by
      rw [scale_det_right d1 d2,det_reverse q v]
      have e := Int.mul_le_mul_of_nonneg_right (show 1≤(b:Int) by omega)
        (show 0≤ -detN v q by omega)
      rw [Int.one_mul] at e
      omega
    obtain ⟨path,hpath,rp,bp⟩ := actual_deep_route_transfer tr c C D q independent sr la lb
    exact (inputSet_iff_physical_trace G U _ _ y).mpr
      ⟨c,x,path,inputHit,subgraph_trace (routeGraph_sub G x old) hpath,rp,bp⟩
  · have h := no_cycle_path_short tR has
    have ll := lp.1
    omega

theorem guarded_support_eq_general (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (p q : Fiber.G) (guard : Guard G (deepThreshold n) p q)
    (shift : CommonShift G (minus (inc q) (inc p)))
    (lp : SafeLength G (deepThreshold n) p)
    (lq : SafeLength G (deepThreshold n) q)
    (U : InputSupport n) (y : Fin n) : inputSet G U p.1 p.2 y=inputSet G U q.1 q.2 y := by
  have shift' := shift.neg
  have e : scale (-1) (minus (inc q) (inc p))=minus (inc p) (inc q) := by ext <;> simp [scale,minus]
  rw [e] at shift'
  have h1 := guarded_hit_transfer_general A k pack p q guard shift lp lq U y
  have h2 := guarded_hit_transfer_general A k pack q p (guard_symm guard) shift' lq lp U y
  cases hp : inputSet G U p.1 p.2 y <;> cases hq : inputSet G U q.1 q.2 y <;> simp_all

end ILR.G2Jan01.W1
#print axioms ILR.G2Jan01.W1.guarded_hit_transfer_general
#print axioms ILR.G2Jan01.W1.guarded_support_eq_general
