import G2Jan01K2RouteDispatch

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

/-- Literal colored directed-edge support of this actual original trace
(including loops and both colors), not the entire original graph. -/
def CircleUses (u : Fin n) (p : List (Step n)) (C : Circle G) : Prop :=
  ∀ e∈edges C.root C.trace,e∈edges u p

def UsedPackingOne (u : Fin n) (p : List (Step n)) (G : Graph n) : Prop :=
  ∀ C D : Circle G, CircleUses u p C → CircleUses u p D → Adj C D

theorem decomposed_circle_uses {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (C : Circle G) (hc : C∈D.circles) :
    CircleUses u p C := by
  intro e he
  apply D.edgeFlow.mem_iff.mpr
  apply List.mem_append_right
  unfold edgeFamily
  exact List.mem_flatMap.mpr ⟨C,hc,he⟩

theorem used_one_anchor_touch {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (pack : UsedPackingOne u p G)
    (A : Circle G) (ha : A∈D.circles) :
    ∀ C∈D.circles, Adj A C :=
  fun C hc => pack A C (decomposed_circle_uses D A ha) (decomposed_circle_uses D C hc)

/-- The all-touch branch keeps only its prescribed original anchor and
at most one genuine originally extracted bridge circle. -/
theorem one_touch_pick {u : Fin n} {p : List (Step n)} {cs : List (Circle G)}
    (hc : Connected u p cs) (A : Circle G) (ha : A∈cs)
    (touch : ∀ C∈cs, Adj A C) :
    ∃ P : Pick u p cs A, P.nodes.Nodup ∧ P.nodes.length≤2 := by
  obtain ⟨X,hX,seen⟩ := root_neighbor hc A ha
  have b1 : Buildable u p [X] := add_root .nil seen
  have b2 : Buildable u p [X,A] := add_adj b1 (by simp) (adjComm.mp (touch X hX))
  obtain ⟨R,nd,len,mem,actual⟩ := dedup_buildable b2
  have few : R.length≤2 := by simpa using len
  refine ⟨⟨R,by omega,?_,actual,(mem A).2 (by simp),?_⟩,nd,few⟩
  · intro C hC
    have hm := (mem C).1 hC
    simp at hm
    rcases hm with rfl|rfl <;> assumption
  · intro C hC
    exact ⟨A,(mem A).2 (by simp),touch C hC⟩

/-- W2b §4.1 when the chosen original parallel circle meets every actual
extracted instance: realize a true original-edge-flow short skeleton
of length at most 3n including its original input head. The full graph
need not have packing one, and no competitor is restricted to support. -/
theorem one_touch_short_skeleton {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (A : Circle G) (ha : A∈D.circles)
    (touch : ∀ C∈D.circles, Adj A C) :
    ∃ S : ShortSkeleton D A, S.skeleton.length+1≤3*n := by
  classical
  obtain ⟨P,nd,few⟩ := one_touch_pick D.linked A ha touch
  obtain ⟨s,hs,hSeen,hR,hB,hEdge⟩ := realize_buildable D.baseTrace P.connected
  obtain ⟨rem,perm⟩ := perm_remaining P.nodes D.circles nd P.subset
  have hBudget := base_budget D
  have hcost := family_cost P.nodes
  have hTotal := counts_length s
  have hBase := counts_length D.base
  have upper := Nat.mul_le_mul_left n few
  have hRed := D.exactRed
  have hBlue := D.exactBlue
  rw [rSum_perm perm,rSum_append] at hRed
  rw [bSum_perm perm,bSum_append] at hBlue
  have bound : s.length+1≤3*n := by omega
  refine ⟨⟨s,P.nodes,rem,hs,by omega,by omega,by omega,perm,?_,?_,?_⟩,bound⟩
  · have hfull := D.edgeFlow
    have hperm := perm.flatMap_right (fun C => edges C.root C.trace)
    have h' : (edgeFamily D.circles).Perm (edgeFamily P.nodes++edgeFamily rem) := by
      simpa [edgeFamily,List.flatMap_append] using hperm
    have joinEdges : (edges u p).Perm ((edges u D.base++edgeFamily P.nodes)++edgeFamily rem) :=
      hfull.trans (by simpa only [List.append_assoc] using h'.append_left (edges u D.base))
    exact joinEdges.trans (hEdge.symm.append_right (edgeFamily rem))
  · intro v hv
    exact (hSeen v).2 (Or.inr ⟨A,P.hasAnchor,hv⟩)
  · intro C hC
    have full : C∈D.circles := perm.mem_iff.mpr (List.mem_append_right _ hC)
    obtain ⟨X,hX,z,hz,hzc⟩ := P.dominates C full
    exact ⟨z,hzc,(hSeen z).2 (Or.inr ⟨X,hX,hz⟩)⟩

/-- Actual used support packing≤1 suffices for the reduced skeleton even
when the full original graph has additional unused disjoint cycles. -/
theorem used_support_one_short_skeleton {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (pack : UsedPackingOne u p G)
    (A : Circle G) (ha : A∈D.circles) :
    ∃ S : ShortSkeleton D A, S.skeleton.length+1≤3*n :=
  one_touch_short_skeleton D A ha (used_one_anchor_touch D pack A ha)

abbrev parallelTo (a b : Nat) (C : Circle G) : Prop :=
  a*blueCount C.trace = b*redCount C.trace

def circleLengths (cs : List (Circle G)) : Nat :=
  (cs.map (fun C => C.trace.length)).sum

theorem circleLengths_eq (cs : List (Circle G)) : circleLengths cs=rSum cs+bSum cs := by
  induction cs with
  | nil => simp [circleLengths,rSum,bSum]
  | cons C cs ih =>
    have c := counts_length C.trace
    simp only [circleLengths,rSum,bSum,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem parallel_instance_exists {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (a b bound : Nat)
    (small : circleLengths (D.circles.filter (fun C => !decide (parallelTo a b C)))≤bound)
    (large : n+bound<p.length+1) :
    ∃ C∈D.circles, parallelTo a b C := by
  classical
  by_contra! none
  have same : D.circles.filter (fun C => !decide (parallelTo a b C))=D.circles := by
    apply List.filter_eq_self.mpr
    intro C hC
    simp [none C hC]
  rw [same,circleLengths_eq] at small
  have base := base_budget D
  have r := D.exactRed
  have b' := D.exactBlue
  have t := counts_length p
  have s := counts_length D.base
  omega

/-- The extreme parallel circle is selected from the true decomposed list.
The nonparallel bound may be the W2b §4 det bound 58n³; this theorem
does not replace it by an assertion about all graph directions. -/
theorem extreme_used_one_skeleton {u w : Fin n} {p : List (Step n)}
    (D : Decomposition G u w p) (pack : UsedPackingOne u p G) (a b bound : Nat)
    (small : circleLengths (D.circles.filter (fun C => !decide (parallelTo a b C)))≤bound)
    (large : n+bound<p.length+1) :
    ∃ A : Circle G, A∈D.circles ∧ parallelTo a b A ∧
      ∃ S : ShortSkeleton D A, S.skeleton.length+1≤3*n := by
  obtain ⟨A,ha,par⟩ := parallel_instance_exists D a b bound small large
  exact ⟨A,ha,par,used_support_one_short_skeleton D pack A ha⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.decomposed_circle_uses
#print axioms ILR.G2Jan01.K2Skeleton.used_support_one_short_skeleton
#print axioms ILR.G2Jan01.K2Skeleton.parallel_instance_exists
#print axioms ILR.G2Jan01.K2Skeleton.extreme_used_one_skeleton

