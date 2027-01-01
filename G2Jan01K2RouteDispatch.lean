import G2Jan01K2SccBudgeted

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

/-- Full original graph, not the support used by a particular target. -/
theorem cyclic_component_cases (pack : PackingAtMostTwo G) :
    (¬Nonempty (Circle G)) ∨
    (∃ A : Circle G, AllCyclesIn G A.root) ∨
    (∃ A B : Circle G, ¬SameSCC G A.root B.root) := by
  classical
  by_cases any : Nonempty (Circle G)
  · obtain ⟨A⟩ := any
    by_cases all : AllCyclesIn G A.root
    · exact Or.inr (Or.inl ⟨A,all⟩)
    · unfold AllCyclesIn at all
      push_neg at all
      exact Or.inr (Or.inr ⟨A,all⟩)
  · exact Or.inl any

theorem short_of_acyclic_route {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (acyc : ∀ z∈u::vertices p, ¬HasClosed G z) :
    p.length+1≤n := by
  have nd := acyclic_sublist_nodup h (u::vertices p) (List.Sublist.refl _) acyc
  simpa [vertices,Nat.add_comm] using nodup_length_le_fin nd

/-- Genuine maximal-cut case distinction for arbitrary real original traces.
The one-block case distinguishes a global packing-one region from the
unique globally cyclic SCC; no target-support statement is substituted. -/
inductive RouteSplit (G : Graph n) (u w : Fin n) (p : List (Step n)) : Prop
  | short : p.length+1≤n → RouteSplit G u w p
  | one (A : Circle G) (C : OneSccCut G A.root u w p) :
      C.pre.length+C.suf.length+(component G A.root).card≤n →
      (RegionPackingOne (G := G) (component G A.root) ∨ AllCyclesIn G A.root) →
      RouteSplit G u w p
  | two (A B : Circle G) (C : SccCut G A.root B.root u w p) :
      ¬SameSCC G A.root B.root →
      (component G A.root).card+(component G B.root).card≤n →
      C.pre.length+C.mid.length+C.suf.length+(component G A.root).card+(component G B.root).card≤n+1 →
      RegionPackingOne (G := G) (component G A.root) →
      RegionPackingOne (G := G) (component G B.root) →
      RouteSplit G u w p

/-- W2/W2b original-graph route dispatch is exhaustive, including targets
which enter neither or only one of two global cyclic SCCs. -/
theorem route_split {u w : Fin n} {p : List (Step n)} (h : Trace G u p w)
    (pack : PackingAtMostTwo G) : RouteSplit G u w p := by
  classical
  rcases cyclic_component_cases pack with none|⟨A,all⟩|⟨A,B,dist⟩
  · exact .short (short_of_acyclic_route h (fun z _ hz => by
      obtain ⟨C,_⟩ := hasClosed_circle_component hz
      exact none ⟨C⟩))
  · by_cases hit : ∃ z∈u::vertices p,SameSCC G A.root z
    · obtain ⟨C,budget⟩ := one_scc_budgeted h all hit
      exact .one A C budget (Or.inr all)
    · exact .short (short_of_acyclic_route h (fun z hz =>
        outside_one_scc_acyclic all (fun hc => hit ⟨z,hz,hc⟩)))
  · by_cases hitA : ∃ z∈u::vertices p,SameSCC G A.root z
    · by_cases hitB : ∃ z∈u::vertices p,SameSCC G B.root z
      · have pA := scc_region_pack pack A B dist _ (fun z hz => (component_mem _ z).1 hz)
        have pB := scc_region_pack pack B A (fun e => dist (same_symm e)) _ (fun z hz => (component_mem _ z).1 hz)
        rcases two_scc_budgeted h pack A B dist hitA hitB with ⟨C,h1,h2⟩|⟨C,h1,h2⟩
        · exact .two A B C dist h1 h2 pA pB
        · exact .two B A C (fun e => dist (same_symm e)) h1 h2 pB pA
      · obtain ⟨C,budget,pA⟩ := two_scc_only_one_hit h pack A B dist hitA
          (fun z hz hc => hitB ⟨z,hz,hc⟩)
        exact .one A C budget (Or.inl pA)
    · by_cases hitB : ∃ z∈u::vertices p,SameSCC G B.root z
      · obtain ⟨C,budget,pB⟩ := two_scc_only_one_hit h pack B A (fun e => dist (same_symm e)) hitB
          (fun z hz hc => hitA ⟨z,hz,hc⟩)
        exact .one B C budget (Or.inl pB)
      · exact .short (short_of_acyclic_route h (fun z hz =>
          outside_two_scc_acyclic pack A B dist z (fun hc => hitA ⟨z,hz,hc⟩) (fun hc => hitB ⟨z,hz,hc⟩)))

/-- If there is a single full-graph cyclic SCC but its region itself is
not packing-one, the two original disjoint anchors are genuinely available. -/
theorem single_complex_anchors {a : Fin n}
    (notOne : ¬RegionPackingOne (G := G) (component G a)) :
    ∃ A B : Circle G, CircleRegion (component G a) A ∧
      CircleRegion (component G a) B ∧ ¬Adj A B := by
  classical
  unfold RegionPackingOne at notOne
  push_neg at notOne
  exact notOne

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.cyclic_component_cases
#print axioms ILR.G2Jan01.K2Skeleton.route_split
#print axioms ILR.G2Jan01.K2Skeleton.single_complex_anchors

