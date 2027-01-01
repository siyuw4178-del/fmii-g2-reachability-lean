import G2Jan01K2ComplexJoin

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

/-- If all genuine original cycles share one direction (or there are none),
the exact original decomposition and true parallel batch restore give
200n³ for every original isolated target, in any SCC arrangement. -/
theorem cubic_global_rank_one (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (allParallel : ∀ u a v b, SimpleCycle G u a → SimpleCycle G v b → detN (circleVector a) (circleVector b)=0)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  by_cases h : totalRed color p+totalBlue color p≤cubicCap n
  · exact ⟨_,_,h,iso⟩
  have long : cubicCap n<totalRed color p+totalBlue color p := by omega
  have np : 0<n := by have hh := u.isLt; omega
  obtain ⟨_,tn,_,cap,_,_⟩ := cubic_numbers n np
  obtain ⟨D⟩ := decompose tr
  have ne : D.circles≠[] := by
    intro e
    have b := base_budget D
    have r := D.exactRed
    have s := D.exactBlue
    rw [e] at r s
    simp [rSum,bSum] at r s
    have fee := total_counts_length color p
    have fee2 := counts_length D.base
    have le : n≤cubicCap n := by
      have nn : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
      have n3 : n*n≤n*n*n := by have t := Nat.mul_le_mul_left (n*n) np; simpa using t
      simp only [cubicCap]
      omega
    have pp := counts_length p
    omega
  have existsAnchor : ∃ C : Circle G, C∈D.circles := by
    cases e : D.circles with
    | nil => exact False.elim (ne e)
    | cons c cs => exact ⟨c,by simp⟩
  obtain ⟨a,ha⟩ := existsAnchor
  have oneSide : ∀ v c, SimpleCycle G v c → 0≤detN (circleVector a.trace) (circleVector c) :=
    fun v c cy => by rw [allParallel a.root a.trace v c a.simple cy]
  have budget : let l := D.circles.filter (fun t=> !parallelFilter (circleVector a.trace) t)
      rSum l+bSum l≤58*n*n*n := by
    have e : D.circles.filter (fun t=> !parallelFilter (circleVector a.trace) t)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have z := allParallel a.root a.trace t.root t.trace a.simple t.simple
      simp [parallelFilter,z]
    rw [e]
    simp [rSum,bSum]
  have outside : ∀ i j, extremeT n≤i+j →
      detN (circleVector a.trace) (i,j)=detN (circleVector a.trace) (totalRed color p,totalBlue color p) →
      OutsideAt G a.trace i j := by
    intro i j _ _ v q sgn cy dis unit bad norm
    have e := allParallel v q a.root a.trace cy a.simple
    rw [e,Int.mul_zero] at bad
    omega
  obtain ⟨i,j,bnd,result⟩ := actual_extreme_from_short_skeleton G U pack u w p color hit D a ha oneSide budget iso
    (extremeT n) tn outside (Nat.lt_of_le_of_lt cap long)
  exact ⟨i,j,Nat.le_trans bnd cap,result⟩

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_global_rank_one
