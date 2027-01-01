import G2Jan01K2ExtremeGeometryFull

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

theorem filtered_nonparallel_budget (G : Graph n) {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (color : Bool) (a d : Fiber.G)
    (apos : 0<len (inc a)) (an : a.1+a.2≤n) (dn : d.1+d.2≤n) (pos : 0<detN a d)
    (neighbor : ∀ v c, SimpleCycle G v c → detN a (circleVector c)≠0 →
        0≤detN d (circleVector c))
    (oldBound : detN a (totalRed color p,totalBlue color p)≤57*((n:Int)*n)*detN a d) :
    let off := D.circles.filter (fun c=> !parallelFilter a c)
    rSum off+bSum off≤58*n*n*n := by
  let par := D.circles.filter (parallelFilter a)
  let off := D.circles.filter (fun c=> !parallelFilter a c)
  let xs := off.map (fun C=>circleVector C.trace)
  let base : Fiber.G := (totalRed color D.base,totalBlue color D.base)
  let old : Fiber.G := (totalRed color p,totalBlue color p)
  have perm : (par++off).Perm D.circles := List.filter_append_perm (parallelFilter a) D.circles
  have pr := rSum_perm perm
  have pb := bSum_perm perm
  rw [rSum_append] at pr
  rw [bSum_append] at pb
  have rp := D.exactRed
  have bp := D.exactBlue
  have oldEq : inc old=plus (inc base) (plus (inc (rSum par,bSum par)) (inc (rSum off,bSum off))) := by
    apply Prod.ext
    · simp only [old,base,inc,plus,totalRed]
      omega
    · simp only [old,base,inc,plus,totalBlue]
      omega
  have parH : detN a (rSum par,bSum par)=0 :=
    parallel_family_height a par (fun C h=>of_decide_eq_true (List.mem_filter.mp h).2)
  have offMass : mass xs=inc (rSum off,bSum off) := circleInstance_mass off
  have heightEq : detN a old=detN a base+height (inc a) (mass xs) := by
    change height (inc a) (inc old)=height (inc a) (inc base)+height (inc a) (mass xs)
    rw [oldEq,height_add,height_add,offMass]
    change detN a base+(detN a (rSum par,bSum par)+detN a (rSum off,bSum off))=detN a base+detN a (rSum off,bSum off)
    rw [parH,Int.zero_add]
  have baseN : base.1+base.2≤n := by
    have q := base_budget D
    have pp := total_counts_length color D.base
    simp only [base]
    omega
  have al : len (inc a)≤(n:Int) := by simp [len,inc]; omega
  have bl : len (inc base)≤(n:Int) := by simp [len,inc]; omega
  have b0 : 0≤len (inc base) := by simp [len,inc]; omega
  have bCost := Int.mul_le_mul al bl b0 (show 0≤(n:Int) by omega)
  have low := (natHeight_bound a base).1
  change detN a old≤57*((n:Int)*n)*detN a d at oldBound
  change -(len (inc a)*len (inc base))≤detN a base at low
  have bud : height (inc a) (mass xs)≤57*((n:Int)*n)*detN a d+(n:Int)*n := by omega
  have gap : ∀ v∈xs, detN a d*((v.1:Int)+v.2)≤((d.1:Int)+d.2)*height (inc a) (inc v) := by
    intro v hv
    obtain ⟨C,h,rfl⟩ := List.mem_map.mp hv
    have filt := (List.mem_filter.mp h).2
    have neq : detN a (circleVector C.trace)≠0 := by
      simpa [parallelFilter] using filt
    have sign := neighbor C.root C.trace C.simple neq
    have hh := extreme_neighbor_gap (inc a) (inc d) (inc (circleVector C.trace)) apos sign
    change detN a d*len (inc (circleVector C.trace))≤len (inc d)*height (inc a) (inc (circleVector C.trace))
    rw [Int.mul_comm (len (inc d))]
    exact hh
  have f := extreme_nonparallel_bound a d xs n pos dn gap bud
  have e := congrArg len offMass
  change len (mass xs)=len (inc (rSum off,bSum off)) at e
  rw [len_mass] at e
  simp only [len,inc] at e
  change rSum off+bSum off≤58*n*n*n
  omega

theorem parallel_extreme_sign (a b v : Fiber.G) (ap : 0<len (inc a)) (bp : 0<len (inc b))
    (par : detN a b=0) (left : 0≤detN a v) :
    0≤detN b v := by
  have eq := det_height_identity (inc a) (inc b) (inc v)
  change detN a v*len (inc b)-detN b v*len (inc a)=detN a b*len (inc v) at eq
  rw [par,Int.zero_mul] at eq
  have h := Int.mul_nonneg left (show 0≤len (inc b) by omega)
  have h' : 0*len (inc a)≤detN b v*len (inc a) := by rw [Int.zero_mul]; omega
  exact Int.le_of_mul_le_mul_right h' ap

theorem parallel_filter_equal {G : Graph n} (a b : Fiber.G) (ap : 0<len (inc a)) (bp : 0<len (inc b))
    (par : detN a b=0) :
    ∀ C : Circle G, parallelFilter a C=parallelFilter b C := by
  intro C
  let v := circleVector C.trace
  have eq := det_height_identity (inc a) (inc b) (inc v)
  change detN a v*len (inc b)-detN b v*len (inc a)=detN a b*len (inc v) at eq
  rw [par,Int.zero_mul] at eq
  have equiv : detN a v=0 ↔ detN b v=0 := by
    constructor
    · intro h
      rw [h,Int.zero_mul,Int.zero_sub] at eq
      have h' : detN b v*len (inc a)=0 := by omega
      rcases Int.mul_eq_zero.mp h' with q|q <;> omega
    · intro h
      rw [h,Int.zero_mul,Int.sub_zero] at eq
      rcases Int.mul_eq_zero.mp eq with q|q <;> omega
  change decide (detN a v=0)=decide (detN b v=0)
  by_cases h : detN a v=0
  · have hb := equiv.mp h
    simp [h,hb]
  · have hb : detN b v≠0 := fun z=>h (equiv.mpr z)
    simp [h,hb]

end ILR.G2Jan01
#print axioms ILR.G2Jan01.filtered_nonparallel_budget
#print axioms ILR.G2Jan01.parallel_extreme_sign
#print axioms ILR.G2Jan01.parallel_filter_equal
