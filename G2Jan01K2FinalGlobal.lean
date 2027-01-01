import G2Jan01K2ActiveCutJoin

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

/-- Complete ν≤2 theorem, no assumptions on SCC arrangement, true rank,
or orientation. Original graph, original input channel, original
isolated endpoint; the cubic bound follows after exhaustive actual route
dispatch. -/
theorem cubic_packing_two_trace (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  classical
  have np : 0<n := by have q := u.isLt; omega
  have nn : n≤n*n := by have q := Nat.mul_le_mul_left n np; simpa using q
  have ns : n*n≤n*n*n := by have q := Nat.mul_le_mul_left (n*n) np; simpa using q
  have cap : n≤cubicCap n := by simp only [cubicCap]; omega
  by_cases rankTwo : ∃ u a v b, SimpleCycle G u a ∧ SimpleCycle G v b ∧ detN (circleVector a) (circleVector b)≠0
  · cases route_split tr pack with
    | short h =>
      have cnt := total_counts_length color p
      exact ⟨_,_,by omega,iso⟩
    | one A C budget which =>
      by_cases pa : RegionPackingOne (G:=G) (component G A.root)
      · rw [C.split] at iso
        exact cubic_one_active_cut G U pack A pa color hit C.preTrace C.blockTrace C.sufTrace C.region budget iso
      · have all : AllCyclesIn G A.root := which.resolve_left pa
        exact cubic_single_complex_rank2 G U pack u w A.root p color hit tr C budget all pa rankTwo iso
    | two A B C dist both budget pA pB =>
      by_cases na : (C.enterA::vertices C.blockA).Nodup
      · have ca := noDup_card_region na C.regionA
        simp only [List.length_cons,vertices_length] at ca
        have budgetB : (C.pre++C.blockA++C.mid).length+C.suf.length+(component G B.root).card≤n := by
          simp only [List.length_append]; omega
        rw [C.split] at iso
        exact cubic_one_active_cut G U pack B pB color hit
          ((C.preTrace.append C.aTrace).append C.middleTrace) C.bTrace C.sufTrace C.regionB budgetB iso
      · by_cases nb : (C.enterB::vertices C.blockB).Nodup
        · have cb := noDup_card_region nb C.regionB
          simp only [List.length_cons,vertices_length] at cb
          have budgetA : C.pre.length+(C.mid++C.blockB++C.suf).length+(component G A.root).card≤n := by
            simp only [List.length_append]; omega
          rw [C.split] at iso
          have iso' : IsPoint (inputSet G U (totalRed color (C.pre++C.blockA++(C.mid++C.blockB++C.suf)))
            (totalBlue color (C.pre++C.blockA++(C.mid++C.blockB++C.suf)))) w := by
            simpa only [List.append_assoc] using iso
          exact cubic_one_active_cut G U pack A pA color hit C.preTrace C.aTrace
            ((C.middleTrace.append C.bTrace).append C.sufTrace) C.regionA budgetA iso'
        · exact cubic_two_repeated_scc U pack A B dist color hit tr iso C budget pA pB na nb rankTwo
  · have all : ∀ u a v b, SimpleCycle G u a → SimpleCycle G v b → detN (circleVector a) (circleVector b)=0 := by
      intro u a v b ha hb
      by_cases ne : detN (circleVector a) (circleVector b)=0
      · exact ne
      · exact False.elim (rankTwo ⟨u,a,v,b,ha,hb,ne⟩)
    exact cubic_global_rank_one G U pack u w p color hit tr all iso

theorem packing_two_same_channel_cubic (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (i j : Nat) (w : Fin n)
    (iso : IsPoint (inputSet G U i j) w) :
    ∃ r b : Nat, 0<r+b ∧ r+b≤cubicCap n ∧ IsPoint (inputSet G U r b) w := by
  have h : inputSet G U i j w=true := by simpa [single] using iso w
  obtain ⟨color,u,p,hit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U i j w).mp h
  rw [←rr,←bb] at iso
  obtain ⟨r,b,bnd,out⟩ := cubic_packing_two_trace G U pack u w p color hit tr iso
  have hh : inputSet G U r b w=true := by simpa [single] using out w
  obtain ⟨c,u,t,_,_,er,eb⟩ := (inputSet_iff_physical_trace G U r b w).mp hh
  have cnt := total_counts_length c t
  exact ⟨r,b,by omega,bnd,out⟩

/-- End-to-end original Boolean FM-II local reachability index upper
bound, same dimension and same number of input channels. -/
theorem packing_two_locally_reachable_cubic (G : Graph n) (U : Inputs n m)
    (npos : 0<n) (pack : PackingAtMostTwo G) (h : LocallyReachable G U) :
    IsReachableIn G U (cubicCap n) := by
  obtain ⟨N,hN,all⟩ := h
  have capPos : 0<cubicCap n := by
    unfold cubicCap
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos npos npos) npos)
  refine ⟨capPos,?_⟩
  intro s
  obtain ⟨k,i,j,hpos,_,hi⟩ := all s
  obtain ⟨r,b,hp,hb,hs⟩ := packing_two_same_channel_cubic G (U k) pack i.val j.val s hi
  exact ⟨k,⟨r,by omega⟩,⟨b,by omega⟩,hp,hb,hs⟩

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_packing_two_trace
#print axioms ILR.G2Jan01.packing_two_same_channel_cubic
#print axioms ILR.G2Jan01.packing_two_locally_reachable_cubic
