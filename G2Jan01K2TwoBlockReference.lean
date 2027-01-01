import G2Jan01K2Rank2Reference
import G2Jan01K2SkeletonSpan
import G2Jan01K2RouteDispatch

namespace ILR.G2Jan01
open Fiber
open K2Skeleton

/-- The two-region decomposition covers the full original graph's cycles,
not only cycles used by the chosen target trace. -/
theorem two_region_all_original_circles {G : Graph n} (pack : PackingAtMostTwo G)
    (A B : Circle G) (dist : ¬SameSCC G A.root B.root) (D : Circle G) :
    CircleRegion (component G A.root) D ∨ CircleRegion (component G B.root) D := by
  rcases (at_most_two_cyclic_components pack A B D).resolve_left dist with h|h
  · exact Or.inl (fun z hz => (component_mem _ _).2 (same_trans h (circle_state_same D z hz)))
  · exact Or.inr (fun z hz => (component_mem _ _).2 (same_trans h (circle_state_same D z hz)))

structure TwoBlockReference (G : Graph n) (A B : Circle G) (u w : Fin n)
    (p : List (Step n)) (C : SccCut G A.root B.root u w p) where
  L : LocalAnchor G (component G A.root) C.enterA C.exitA C.blockA
  R : LocalAnchor G (component G B.root) C.enterB C.exitB C.blockB
  ref : List (Step n)
  fixed : ref=C.pre++L.base++C.mid++R.base++C.suf
  tr : Trace G u ref w
  short : ref.length+1≤6*n
  anchored : ∀ v c, SimpleCycle G v c → ∃ z, z∈vertices c ∧ z∈u::vertices ref
  exactR : redCount p=redCount ref+rSum (L.rest++R.rest)
  exactB : blueCount p=blueCount ref+bSum (L.rest++R.rest)

/-- The actual two maximal SCC visits each contain a true closed step.
Anchoring one actual extracted circle in each produces a reference along
the original cross-component route. The original graph's ν≤2 forces all
its true cycles to be covered by this two-anchor reference. -/
theorem two_repeated_block_reference {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (pack : PackingAtMostTwo G) (A B : Circle G) (dist : ¬SameSCC G A.root B.root)
    (C : SccCut G A.root B.root u w p)
    (budget : C.pre.length+C.mid.length+C.suf.length+(component G A.root).card+(component G B.root).card≤n+1)
    (pA : RegionPackingOne (G := G) (component G A.root))
    (pB : RegionPackingOne (G := G) (component G B.root))
    (ncA : ¬(C.enterA::vertices C.blockA).Nodup)
    (ncB : ¬(C.enterB::vertices C.blockB).Nodup) :
    Nonempty (TwoBlockReference G A B u w p C) := by
  obtain ⟨L⟩ := compress_local C.aTrace (component G A.root) C.regionA ncA
  obtain ⟨R⟩ := compress_local C.bTrace (component G B.root) C.regionB ncB
  let ref := C.pre++L.base++C.mid++R.base++C.suf
  have tr : Trace G u ref w := (((C.preTrace.append L.actual).append C.middleTrace).append R.actual).append C.sufTrace
  have szL := L.small
  have szR := R.small
  have disj : Disjoint (component G A.root) (component G B.root) := Finset.disjoint_left.mpr
    (fun z hA hB => dist (same_trans ((component_mem _ _).1 hA) (same_symm ((component_mem _ _).1 hB))))
  have sumcard : (component G A.root).card+(component G B.root).card≤n := by
    have h := Finset.card_le_card (show component G A.root ∪ component G B.root ⊆ Finset.univ from fun z _=>Finset.mem_univ z)
    rw [Finset.card_union_of_disjoint disj] at h
    simpa using h
  have np : 0<n := by have := u.isLt; omega
  have short : ref.length+1≤6*n := by simp [ref]; omega
  have sameA (z : Fin n) (hz : z∈C.enterA::vertices L.base) : z∈u::vertices ref := by
    rcases List.mem_cons.mp hz with e|hz
    · rw [e]
      have h := Trace.endpoint_in_seen C.preTrace
      simp only [ref,vertices_append,List.mem_cons,List.mem_append] at h ⊢
      tauto
    · simp [ref,vertices_append,List.mem_append,hz]
  have sameB (z : Fin n) (hz : z∈C.enterB::vertices R.base) : z∈u::vertices ref := by
    rcases List.mem_cons.mp hz with e|hz
    · rw [e]
      have h := Trace.endpoint_in_seen ((C.preTrace.append L.actual).append C.middleTrace)
      simp only [ref,vertices_append,List.mem_cons,List.mem_append] at h ⊢
      tauto
    · simp [ref,vertices_append,List.mem_append,hz]
  have er := congrArg redCount C.split
  have eb := congrArg blueCount C.split
  have rL := L.redExact
  have bL := L.blueExact
  have rR := R.redExact
  have bR := R.blueExact
  refine ⟨⟨L,R,ref,rfl,tr,short,?_,?_,?_⟩⟩
  · intro v c cy
    let D : Circle G := ⟨v,c,cy⟩
    rcases two_region_all_original_circles pack A B dist D with ha|hb
    · obtain ⟨z,hz,hseen⟩ := local_all_circles_meet L pA D ha
      exact ⟨z,hz,sameA z hseen⟩
    · obtain ⟨z,hz,hseen⟩ := local_all_circles_meet R pB D hb
      exact ⟨z,hz,sameB z hseen⟩
  · simp [ref,redCount_append,rSum_append] at er ⊢
    omega
  · simp [ref,blueCount_append,bSum_append] at eb ⊢
    omega

/-- Removed true circles give exact signed span (in fact this case is a
nonnegative list) after including the unchanged original input edge. -/
theorem two_block_reference_span {G : Graph n} {A B : Circle G} {u w : Fin n} {p : List (Step n)}
    {C : SccCut G A.root B.root u w p} (F : TwoBlockReference G A B u w p C)
    (color : Bool) :
    Span (selectedVectors G (fun _ _=>True))
      (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed color F.ref,totalBlue color F.ref))) := by
  let Ds := selectedVectors G (fun _ _=>True)
  let cs := F.L.rest++F.R.rest
  let ys := cs.map (fun C=>circleVector C.trace)
  have h := span_add_mass Ds ys Span.zero (circleInstance_mem cs)
  have e : plus (0,0) (mass ys)=mass ys := by apply Prod.ext <;> simp [plus]
  rw [e,circleInstance_mass cs] at h
  have er := F.exactR
  have eb := F.exactB
  have eq : minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed color F.ref,totalBlue color F.ref))
      = inc (rSum cs,bSum cs) := by
    cases color <;> apply Prod.ext <;> simp [totalRed,totalBlue,minus,inc,cs] <;> omega
  rw [eq]
  exact h

/-- W2 both-repeat actual two-SCC case, joined to the previously verified
rank-two geometry and full-original-graph competitive pumping. -/
theorem cubic_two_repeated_scc {G : Graph n} (U : InputSupport n)
    (pack : PackingAtMostTwo G) (A B : Circle G) (dist : ¬SameSCC G A.root B.root)
    {u w : Fin n} {p : List (Step n)} (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (C : SccCut G A.root B.root u w p)
    (budget : C.pre.length+C.mid.length+C.suf.length+(component G A.root).card+(component G B.root).card≤n+1)
    (pA : RegionPackingOne (G := G) (component G A.root))
    (pB : RegionPackingOne (G := G) (component G B.root))
    (ncA : ¬(C.enterA::vertices C.blockA).Nodup)
    (ncB : ¬(C.enterB::vertices C.blockB).Nodup)
    (rankTwo : ∃ u a v b, SimpleCycle G u a ∧ SimpleCycle G v b ∧ detN (circleVector a) (circleVector b)≠0) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  obtain ⟨F⟩ := two_repeated_block_reference pack A B dist C budget pA pB ncA ncB
  exact cubic_all_rank2_with_reference G U pack u w u p F.ref color color hit tr hit F.tr F.short F.anchored
    rankTwo iso (two_block_reference_span F color)

end ILR.G2Jan01

#print axioms ILR.G2Jan01.two_region_all_original_circles
#print axioms ILR.G2Jan01.two_repeated_block_reference
#print axioms ILR.G2Jan01.two_block_reference_span
#print axioms ILR.G2Jan01.cubic_two_repeated_scc

