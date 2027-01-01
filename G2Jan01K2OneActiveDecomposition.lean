import G2Jan01K2OneActiveReference

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

/-- Complete W1c actual route theorem when all original extracted cycles
belong to one of two genuine intersecting families. Short skeleton is
constructed from the actual original decomposition; the whole other
family may include every unused original graph edge. -/
theorem cubic_one_active_decomposition (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (P : CircleGroup G)
    (meet : GroupIntersects G P) (otherMeet : GroupIntersects G (fun u p=>¬P u p))
    (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true)
    (D : Decomposition G u w p)
    (active : ∀ C∈D.circles, P C.root C.trace)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  by_cases short : totalRed color p+totalBlue color p≤cubicCap n
  · exact ⟨_,_,short,iso⟩
  have np : 0<n := by have q := u.isLt; omega
  have nn : n≤n*n := by have q := Nat.mul_le_mul_left n np; simpa using q
  have ns : n*n≤n*n*n := by have q := Nat.mul_le_mul_left (n*n) np; simpa using q
  have cap : n≤cubicCap n := by simp only [cubicCap]; omega
  have nonempty : D.circles≠[] := by
    intro e
    have b := base_budget D
    have r := D.exactRed
    have bb := D.exactBlue
    rw [e] at r bb
    simp [rSum,bSum] at r bb
    have c := total_counts_length color p
    have d := counts_length D.base
    have q := counts_length p
    omega
  have ext : ∃ C : Circle G, C∈D.circles := by
    cases e : D.circles with
    | nil => exact False.elim (nonempty e)
    | cons c cs => exact ⟨c,by simp⟩
  obtain ⟨A,ha⟩ := ext
  obtain ⟨S⟩ := short_skeleton D pack A ha
  have anchorP : P A.root A.trace := active A ha
  have anchored : ∀ v c, SimpleCycle G v c → P v c →
      ∃ z, z∈vertices c ∧ z∈u::vertices S.skeleton := by
    intro v c cy hp
    obtain ⟨z,zc,za⟩ := meet v c A.root A.trace cy A.simple hp anchorP
    exact ⟨z,zc,S.anchorVisited z za⟩
  let xs := S.rest.map (fun C=>circleVector C.trace)
  have mem : ∀ v∈xs, v∈selectedVectors G P := by
    intro v hv
    obtain ⟨C,hC,eq⟩ := List.mem_map.mp hv
    have hD : C∈D.circles := S.originalInstances.symm.mem_iff.mp (List.mem_append.mpr (Or.inr hC))
    exact (selectedVectors_iff G _ _).mpr ⟨C.root,C.trace,C.simple,active C hD,eq.symm⟩
  have rel : inc (totalRed color p,totalBlue color p)=plus (inc (totalRed color S.skeleton,totalBlue color S.skeleton)) (mass xs) := by
    rw [show mass xs=inc (rSum S.rest,bSum S.rest) from circleInstance_mass S.rest]
    apply Prod.ext
    · have r := S.exactR
      simp only [inc,plus,totalRed,Int.ofNat_add]
      omega
    · have b := S.exactB
      simp only [inc,plus,totalBlue,Int.ofNat_add]
      omega
  exact cubic_one_active_reference G U P meet otherMeet u w S.skeleton color hit S.actual S.short
    anchored (totalRed color p,totalBlue color p) iso xs mem rel

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_one_active_decomposition
