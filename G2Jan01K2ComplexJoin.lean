import G2Jan01K2Rank2Reference
import G2Jan01K2ComplexReference

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

/-- SCC preparation is now mechanically joined with full rank-two W2b
geometry: fixed exterior, true reference support and original circle
lattice are supplied by the actual maximal SCC cut, not free axioms. -/
theorem cubic_single_complex_rank2 (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w a : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (C : OneSccCut G a u w p)
    (budget : C.pre.length+C.suf.length+(component G a).card≤n)
    (all : AllCyclesIn G a) (notOne : ¬RegionPackingOne (G:=G) (component G a))
    (rankTwo : ∃ u a v b, SimpleCycle G u a ∧ SimpleCycle G v b ∧ detN (circleVector a) (circleVector b)≠0)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  obtain ⟨R⟩ := complex_reference C budget pack all notOne
  let Ds := selectedVectors G (fun _ _=>True)
  let xs := R.positive.map (fun q=>circleVector q.trace)
  let ys := R.negative.map (fun q=>circleVector q.trace)
  have h1 := span_add_mass Ds xs Span.zero (circleInstance_mem R.positive)
  have h2 := span_sub_mass Ds ys h1 (circleInstance_mem R.negative)
  have e1 : plus (0,0) (mass xs)=mass xs := by apply Prod.ext <;> simp [plus]
  rw [e1] at h2
  have xc : mass xs=inc (rSum R.positive,bSum R.positive) := circleInstance_mass R.positive
  have yd : mass ys=inc (rSum R.negative,bSum R.negative) := circleInstance_mass R.negative
  rw [xc,yd] at h2
  have e : minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed color R.path,totalBlue color R.path))=
    minus (inc (rSum R.positive,bSum R.positive)) (inc (rSum R.negative,bSum R.negative)) := by
    apply Prod.ext
    · have r := R.latticeR
      simp only [minus,inc,totalRed,Int.ofNat_add]
      omega
    · have b := R.latticeB
      simp only [minus,inc,totalBlue,Int.ofNat_add]
      omega
  have lat : Span Ds (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed color R.path,totalBlue color R.path))) := by
    rwa [e]
  have anchor : ∀ v c, SimpleCycle G v c → ∃ z, z∈vertices c ∧ z∈u::vertices R.path := by
    intro v c cy
    obtain ⟨z,h1,h2⟩ := R.everyCircleMeets ⟨v,c,cy⟩
    exact ⟨z,h2,h1⟩
  exact cubic_all_rank2_with_reference G U pack u w u p R.path color color hit tr hit R.actual R.small anchor rankTwo iso lat

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_single_complex_rank2
