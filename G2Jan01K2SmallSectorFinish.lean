import G2Jan01K2DispatchHelpers

namespace ILR.G2Jan01

open Fiber

theorem finish_left_small_sector (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w uref : Fin n) (p ref : List (Step n))
    (color refColor : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (rhit : entry U refColor uref=true) (rtr : Trace G uref ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c → ∃ z, z∈vertices c ∧ z∈uref::vertices ref)
    (ua ub : Fin n) (qa qb : List (Step n))
    (ca : SimpleCycle G ua qa) (cb : SimpleCycle G ub qb)
    (pos : 0<detN (circleVector qa) (circleVector qb))
    (adj : ∀ v c, SimpleCycle G v c →
        0≤detN (circleVector c) (circleVector qa) ∨ 0≤detN (circleVector qb) (circleVector c))
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed refColor ref,totalBlue refColor ref))))
    (small0 : 0≤height (inc (circleVector qa))
        (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed refColor ref,totalBlue refColor ref))))
    (small : height (inc (circleVector qa))
        (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed refColor ref,totalBlue refColor ref)))
         ≤(sectorH n:Int)*detN (circleVector qa) (circleVector qb))
    (long : cubicCap n<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let a := circleVector qa
  let b := circleVector qb
  let base : Fiber.G := (totalRed refColor ref,totalBlue refColor ref)
  let old : Fiber.G := (totalRed color p,totalBlue color p)
  let m := minus (inc old) (inc base)
  have np : 0<n := by have q := ua.isLt; omega
  obtain ⟨Hbig,_,_,_,_,oneCap⟩ := cubic_numbers n np
  by_cases inside : ∃ v c, SimpleCycle G v c ∧ detN a (circleVector c)<0
  · obtain ⟨uc,qc,cc,neg⟩ := inside
    have msmall : height (inc a) m≤(10:Int)*((n:Int)*n)*detN a b := by
      change height (inc a) m≤(sectorH n:Int)*detN a b at small
      simpa [sectorH,Int.ofNat_mul] using small
    have bCnt := total_counts_length refColor ref
    have bFee : base.1+base.2≤6*n := by simp [base]; omega
    have mLen : len m=(old.1:Int)+old.2-base.1-base.2 := by simp [m,len,minus,inc]; omega
    have ml : (max ((sectorH n+n*n+10*(n*n))*n) ((10+6)*n*n*n+n*n*n):Nat)<len m := by
      change cubicCap n<old.1+old.2 at long
      omega
    obtain ⟨i,j,cap,result⟩ := cubic_internal_one_sector G U pack uref w ref refColor rhit rtr sizeRef anchored
      ua ub uc qa qb qc ca cb cc pos neg adj old iso lat (sectorH n) 10 Hbig small0 msmall ml
    exact ⟨i,j,Nat.le_trans cap oneCap,result⟩
  · have oneSide : ∀ v c, SimpleCycle G v c → 0≤detN a (circleVector c) := by
      intro v c h
      by_cases bad : detN a (circleVector c)<0
      · exact False.elim (inside ⟨v,c,h,bad⟩)
      · omega
    have next : ∀ v c, SimpleCycle G v c → detN a (circleVector c)≠0 → 0≤detN b (circleVector c) := by
      intro v c h neq
      rcases adj v c h with l|r
      · have one := oneSide v c h
        have anti := height_antisymm (inc a) (inc (circleVector c))
        change detN a (circleVector c)= -detN (circleVector c) a at anti
        change 0≤detN (circleVector c) a at l
        omega
      · exact r
    exact finish_left_extreme G U pack u w ua p ref color refColor hit tr iso sizeRef a b
      (cycleVector_pos ca) (cycleVector_pos cb) (cycleVector_le ca) (cycleVector_le cb) pos oneSide next small long

end ILR.G2Jan01
#print axioms ILR.G2Jan01.finish_left_small_sector
