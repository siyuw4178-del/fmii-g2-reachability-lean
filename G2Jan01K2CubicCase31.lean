import G2Jan01K2RightSector

namespace ILR.G2Jan01

open Fiber

/-- W2b §3.1, actual graph theorem for the two-large-coefficient case.
The reference path is a concrete original input trace, and the full
original cycle family is used both for the lattice and all competitors. -/
theorem cubic_two_large_sector (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (ref : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c →
       ∃ z, z∈vertices c ∧ z∈u::vertices ref)
    (ua ub : Fin n) (qa qb : List (Step n))
    (ca : SimpleCycle G ua qa) (cb : SimpleCycle G ub qb)
    (pos : 0<detN (circleVector qa) (circleVector qb))
    (adj : ∀ v c, SimpleCycle G v c →
       0≤detN (circleVector c) (circleVector qa) ∨
       0≤detN (circleVector qb) (circleVector c))
    (old : Fiber.G) (iso : IsPoint (inputSet G U old.1 old.2) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc old) (inc (totalRed color ref,totalBlue color ref))))
    (H : Nat) (largeH : 7*n*n<H)
    (bigA : (H:Int)*detN (circleVector qa) (circleVector qb) ≤
       height (minus (inc old) (inc (totalRed color ref,totalBlue color ref))) (inc (circleVector qb)))
    (bigB : (H:Int)*detN (circleVector qa) (circleVector qb) ≤
       height (inc (circleVector qa)) (minus (inc old) (inc (totalRed color ref,totalBlue color ref)))) :
    ∃ i j : Nat, i+j≤6*n+(2*H+2*n*n)*n ∧ IsPoint (inputSet G U i j) w := by
  let a := circleVector qa
  let b := circleVector qb
  let base : Fiber.G := (totalRed color ref,totalBlue color ref)
  let Ds := selectedVectors G (fun _ _=>True)
  have aD : a∈Ds := (selectedVectors_iff G _ _).mpr ⟨ua,qa,ca,True.intro,rfl⟩
  have bD : b∈Ds := (selectedVectors_iff G _ _).mpr ⟨ub,qb,cb,True.intro,rfl⟩
  have np : 1≤n := by have ll := ca.length_le; have pp := ca.1; omega
  have ns : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
  have eq7 : 7*n*n=7*(n*n) := by rw [Nat.mul_assoc]
  have largeH' : 7*(n*n)<H := by rwa [←eq7]
  have HH : n*n≤H := by omega
  have baseN : base.1+base.2≤6*n := by
    have count := total_counts_length color ref
    simp only [base]; omega
  obtain ⟨ea,ea0,eaN,guardA⟩ := actual_batch_selector G ua qa ca
  obtain ⟨eb,eb0,ebN,guardB⟩ := actual_batch_selector G ub qb cb
  obtain ⟨xs,k,l,mem,feeN,relation,left,right⟩ := two_direction_trim Ds a b n H ea eb
    (selectedVectors_budget G _) aD bD pos ea0 eb0 HH lat bigA bigB
  let i := base.1+(parikhSum xs).1
  let j := base.2+(parikhSum xs).2
  have hi : (H:Int)*detN a b≤height (inc (parikhSum xs)) (inc b) := left
  have hj : (H:Int)*detN a b≤height (inc a) (inc (parikhSum xs)) := right
  have hnon : 0≤(H:Int)*detN a b := Int.mul_nonneg (by omega) (Int.le_of_lt pos)
  have left0 : 0≤height (inc (parikhSum xs)) (inc b) := by omega
  have right0 : 0≤height (inc a) (inc (parikhSum xs)) := by omega
  have ap : 0<len (inc a) := cycleVector_pos ca
  have bp : 0<len (inc b) := cycleVector_pos cb
  have large : n<i+j := by
    have le := cramer_large_fee a b xs H pos ap bp left right0
    simp only [i,j,fee] at le ⊢
    omega
  have oa : OutsideAt G qa i j := by
    intro v c sgn hc _ unit strict _
    exact sector_guard_offset (circleVector c) a b (parikhSum xs) base H n sgn
      pos ap bp (cycleVector_pos hc) (cycleVector_le hc) baseN largeH
      (adj v c hc) unit strict hi right0
  have ob : OutsideAt G qb i j := by
    intro v c sgn hc _ unit strict _
    exact sector_guard_offset_right (circleVector c) a b (parikhSum xs) base H n sgn
      pos ap bp (cycleVector_pos hc) (cycleVector_le hc) baseN largeH
      (adj v c hc) unit strict hj left0
  have gA := guardA i j k large oa
  have gB := guardB i j l large ob
  have realIso := two_trim_actual_isolation G U pack u w ref color hit tr (fun _ _=>True)
    (fun v c h _ => anchored v c h) xs mem (ua,qa,k*ea) (ub,qb,l*eb) ca cb old iso
    (by simp only [i,j,base,fee] at large ⊢; omega) relation gA gB
  refine ⟨i,j,?_,realIso⟩
  have bound : H+ea+(H+eb)≤2*H+2*n*n := by
    have eq : 2*n*n=2*(n*n) := by rw [Nat.mul_assoc]
    rw [eq]
    omega
  have bds := Nat.mul_le_mul_right n bound
  simp only [i,j,fee] at feeN ⊢
  omega

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_two_large_sector
