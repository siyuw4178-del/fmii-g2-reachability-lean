import G2Jan01K2RightFinish

namespace ILR.G2Jan01

open Fiber

noncomputable def originalDirections (G : Graph n) : List V :=
  (selectedVectors G (fun _ _=>True)).map inc

theorem actual_direction_member (G : Graph n) (u : Fin n) (p : List (Step n)) (cy : SimpleCycle G u p) :
    inc (circleVector p)∈originalDirections G := by
  exact List.mem_map.mpr ⟨_,(selectedVectors_iff G _ _).mpr ⟨u,p,cy,True.intro,rfl⟩,rfl⟩

theorem actual_direction_iff (G : Graph n) (v : V) :
    v∈originalDirections G ↔ ∃ u p, SimpleCycle G u p ∧ v=inc (circleVector p) := by
  constructor
  · intro hv
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hv
    obtain ⟨u,p,cy,_,rfl⟩ := (selectedVectors_iff G _ _).mp ha
    exact ⟨u,p,cy,eq.symm⟩
  · rintro ⟨u,p,cy,rfl⟩
    exact actual_direction_member G u p cy

/-- All W2b rank-two geometry is composed into one same-channel real graph
theorem. The actual original short reference and signed-lattice condition
are the only two inputs from SCC preparation. No near-direction
hypothesis, adjacent rays, or cone assumptions remain in the statement. -/
theorem cubic_all_rank2_with_reference (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w uref : Fin n) (p ref : List (Step n))
    (color rc : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (rhit : entry U rc uref=true) (rtr : Trace G uref ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c → ∃ z, z∈vertices c ∧ z∈uref::vertices ref)
    (rankTwo : ∃ u a v b, SimpleCycle G u a ∧ SimpleCycle G v b ∧ detN (circleVector a) (circleVector b)≠0)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref)))) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let base : Fiber.G := (totalRed rc ref,totalBlue rc ref)
  let old : Fiber.G := (totalRed color p,totalBlue color p)
  let m := minus (inc old) (inc base)
  by_cases short : old.1+old.2≤cubicCap n
  · exact ⟨old.1,old.2,short,iso⟩
  have long : cubicCap n<old.1+old.2 := by omega
  have np : 0<n := by have h := u.isLt; omega
  have nn : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
  have n3 : n*n≤n*n*n := by have t := Nat.mul_le_mul_left (n*n) np; simpa using t
  have bCount := total_counts_length rc ref
  have bFee : base.1+base.2≤6*n := by simp only [base]; omega
  have mLen : len m=(old.1:Int)+old.2-base.1-base.2 := by simp [m,len,minus,inc]; omega
  have ccap : cubicCap n=200*(n*n*n) := rfl
  have mp : 0<len m := by omega
  let L := originalDirections G
  have allPos : ∀ v∈L, 0<len v := by
    intro x hx
    obtain ⟨v,c,h,rfl⟩ := (actual_direction_iff G x).mp hx
    exact cycleVector_pos h
  have r2 : ∃ a∈L, ∃ b∈L, height a b≠0 := by
    obtain ⟨u,a,v,b,ha,hb,nn⟩ := rankTwo
    exact ⟨inc (circleVector a),actual_direction_member G u a ha,inc (circleVector b),actual_direction_member G v b hb,nn⟩
  have H0 : 0≤(sectorH n:Int) := by omega
  obtain ⟨Hbig,_,_,_,twoCap,_⟩ := cubic_numbers n np
  rcases finite_sector_or_extreme L m allPos mp r2 with left|right|sector
  · obtain ⟨a,aL,d,dL,pos,ext,bot,next⟩ := left
    obtain ⟨ua,qa,ca,ea⟩ := (actual_direction_iff G a).mp aL
    obtain ⟨ud,qd,cd,ed⟩ := (actual_direction_iff G d).mp dL
    subst a
    subst d
    have bot' : ∀ v c, SimpleCycle G v c → 0≤detN (circleVector qa) (circleVector c) :=
      fun v c h=>bot _ (actual_direction_member G v c h)
    have next' : ∀ v c, SimpleCycle G v c → detN (circleVector qa) (circleVector c)≠0 →
        0≤detN (circleVector qd) (circleVector c) :=
      fun v c h neq=>next _ (actual_direction_member G v c h) neq
    have small : height (inc (circleVector qa)) m≤(sectorH n:Int)*detN (circleVector qa) (circleVector qd) := by
      have h := Int.mul_nonneg H0 (show 0≤detN (circleVector qa) (circleVector qd) from Int.le_of_lt pos)
      omega
    exact finish_left_extreme G U pack u w ua p ref color rc hit tr iso sizeRef
      (circleVector qa) (circleVector qd) (cycleVector_pos ca) (cycleVector_pos cd)
      (cycleVector_le ca) (cycleVector_le cd) pos bot' next' small long
  · obtain ⟨a,aL,d,dL,pos,ext,top,next⟩ := right
    obtain ⟨ua,qa,ca,ea⟩ := (actual_direction_iff G a).mp aL
    obtain ⟨ud,qd,cd,ed⟩ := (actual_direction_iff G d).mp dL
    subst a
    subst d
    have top' : ∀ v c, SimpleCycle G v c → 0≤detN (circleVector c) (circleVector qa) :=
      fun v c h=>top _ (actual_direction_member G v c h)
    have next' : ∀ v c, SimpleCycle G v c → detN (circleVector c) (circleVector qa)≠0 →
        0≤detN (circleVector c) (circleVector qd) :=
      fun v c h neq=>next _ (actual_direction_member G v c h) neq
    have small : height m (inc (circleVector qa))≤(sectorH n:Int)*detN (circleVector qd) (circleVector qa) := by
      have h := Int.mul_nonneg H0 (show 0≤detN (circleVector qd) (circleVector qa) from Int.le_of_lt pos)
      omega
    exact finish_right_extreme G U pack u w ua p ref color rc hit tr iso sizeRef
      (circleVector qa) (circleVector qd) (cycleVector_pos ca) (cycleVector_pos cd)
      (cycleVector_le ca) (cycleVector_le cd) pos top' next' small long
  · obtain ⟨a,aL,b,bL,pos,ap,pb,adj⟩ := sector
    obtain ⟨ua,qa,ca,ea⟩ := (actual_direction_iff G a).mp aL
    obtain ⟨ub,qb,cb,eb⟩ := (actual_direction_iff G b).mp bL
    subst a
    subst b
    let N := detN (circleVector qa) (circleVector qb)
    have adj' : ∀ v c, SimpleCycle G v c →
      0≤detN (circleVector c) (circleVector qa) ∨ 0≤detN (circleVector qb) (circleVector c) :=
      fun v c h=>adj _ (actual_direction_member G v c h)
    by_cases low : height (inc (circleVector qa)) m≤(sectorH n:Int)*N
    · exact finish_left_small_sector G U pack u w uref p ref color rc hit tr rhit rtr sizeRef anchored
        ua ub qa qb ca cb pos adj' iso lat ap low long
    · by_cases low2 : height m (inc (circleVector qb))≤(sectorH n:Int)*N
      · exact finish_right_small_sector G U pack u w uref p ref color rc hit tr rhit rtr sizeRef anchored
          ua ub qa qb ca cb pos adj' iso lat (Int.le_of_lt pb) low2 long
      · have big1 : (sectorH n:Int)*N≤height m (inc (circleVector qb)) := by omega
        have big2 : (sectorH n:Int)*N≤height (inc (circleVector qa)) m := by omega
        obtain ⟨i,j,cap,isol⟩ := cubic_two_large_sector G U pack uref w ref rc rhit rtr sizeRef anchored
          ua ub qa qb ca cb pos adj' old iso lat (sectorH n) Hbig big1 big2
        exact ⟨i,j,Nat.le_trans cap twoCap,isol⟩

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_all_rank2_with_reference
