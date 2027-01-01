
import G2Jan01K2SkeletonScc
import Mathlib.Data.Finset.Card

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

def InRegion (R : Finset (Fin n)) (u : Fin n) (p : List (Step n)) : Prop :=
  ∀ v∈u::vertices p, v∈R

def CircleRegion (R : Finset (Fin n)) (C : Circle G) : Prop :=
  ∀ v∈vertices C.trace, v∈R

def RegionPackingOne (R : Finset (Fin n)) : Prop :=
  ∀ C D : Circle G, CircleRegion R C → CircleRegion R D → Adj C D

theorem noDup_card_region {R : Finset (Fin n)} {l : List (Fin n)}
    (nd : l.Nodup) (h : ∀ v∈l,v∈R) : l.length≤R.card := by
  rw [← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_card (fun v hv => h v (List.mem_toFinset.mp hv))

theorem base_region {u w : Fin n} {p : List (Step n)} (D : Decomposition G u w p)
    (R : Finset (Fin n)) (h : InRegion R u p) :
    InRegion R u D.base ∧ D.base.length+1≤R.card ∧ ∀ C∈D.circles, CircleRegion R C := by
  have hbase : InRegion R u D.base :=
    fun v hv => h v ((D.support v).2 (Or.inl hv))
  refine ⟨hbase,?_,fun C hC v hv => h v ((D.support v).2 (Or.inr ⟨C,hC,hv⟩))⟩
  have hl := noDup_card_region D.baseNodup hbase
  simpa [vertices] using hl

theorem circle_card_region {R : Finset (Fin n)} {C : Circle G}
    (hc : CircleRegion R C) : C.trace.length≤R.card := by
  have hl := noDup_card_region C.simple.2.2 hc
  simpa [vertices] using hl

/-- For a true SCC with a disjoint cyclic SCC, the region packing-one
hypothesis is derived from the actual global packing-two property. -/
theorem scc_region_pack (pack : PackingAtMostTwo G) (A B : Circle G)
    (dist : ¬ SameSCC G A.root B.root)
    (R : Finset (Fin n)) (hR : ∀ v∈R,SameSCC G A.root v) : RegionPackingOne (G := G) R := by
  intro C D hc hd
  exact two_components_each_packing_one pack A B dist C D
    (hR _ (hc _ (Trace.end_in_dest C.simple.2.1 C.simple.1)))
    (hR _ (hd _ (Trace.end_in_dest D.simple.2.1 D.simple.1)))

structure LocalAnchor (G : Graph n) (R : Finset (Fin n)) (u w : Fin n)
    (p : List (Step n)) where
  base : List (Step n)
  anchor : Circle G
  rest : List (Circle G)
  actual : Trace G u base w
  small : base.length+2≤3*R.card
  used : InRegion R u base
  anchorRegion : CircleRegion R anchor
  restRegion : ∀ C∈rest,CircleRegion R C
  redExact : redCount p=redCount base+rSum rest
  blueExact : blueCount p=blueCount base+bSum rest
  edgeFlow : (edges u p).Perm (edges u base++edgeFamily rest)
  visitsAnchor : ∀ v∈vertices anchor.trace,v∈u::vertices base

/-- W2 §2 anchor inside the original walk. Removing true cycles on each
side of it yields a short actual same-end route of ≤3s−2 edges; the entire
removed edge-flow remains in the same original region. -/
theorem compress_local {u w : Fin n} {p : List (Step n)} (h : Trace G u p w)
    (R : Finset (Fin n)) (hR : InRegion R u p) (nc : ¬(u::vertices p).Nodup) :
    Nonempty (LocalAnchor G R u w p) := by
  obtain ⟨a,c,b,o,eq,ha,hc,hb⟩ := h.extract_simple_cycle nc
  let C : Circle G := ⟨o,c,hc⟩
  have hca : CircleRegion R C := by
    intro v hv
    apply hR
    rw [eq,vertices_append,vertices_append]
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hv))))
  have hpa : InRegion R u a := by
    intro v hv
    apply hR
    rw [eq,vertices_append,vertices_append]
    simp only [List.mem_cons,List.mem_append] at hv ⊢
    tauto
  have hpb : InRegion R o b := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hca _ (Trace.end_in_dest hc.2.1 hc.1)
    · apply hR
      rw [eq,vertices_append,vertices_append]
      exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hv))
  obtain ⟨U⟩ := decompose ha
  obtain ⟨V⟩ := decompose hb
  obtain ⟨hU,lU,cU⟩ := base_region U R hpa
  obtain ⟨hV,lV,cV⟩ := base_region V R hpb
  have lc : c.length≤R.card := circle_card_region hca
  let s := U.base++c++V.base
  have hs : Trace G u s w := (U.baseTrace.append hc.2.1).append V.baseTrace
  refine ⟨⟨s,C,U.circles++V.circles,hs,?_,?_,hca,?_,?_,?_,?_,?_⟩⟩
  · simp [s]; omega
  · intro v hv
    simp [s,vertices_append,List.mem_cons,List.mem_append] at hv
    rcases hv with rfl | ha' | hc' | hb'
    · exact hU _ (by simp)
    · exact hU _ (List.mem_cons_of_mem _ ha')
    · exact hca _ hc'
    · exact hV _ (List.mem_cons_of_mem _ hb')
  · intro D hD
    rcases List.mem_append.mp hD with hD|hD
    · exact cU D hD
    · exact cV D hD
  · have e1 := U.exactRed
    have e2 := V.exactRed
    rw [eq,rSum_append]
    simp [s,redCount_append]
    omega
  · have e1 := U.exactBlue
    have e2 := V.exactBlue
    rw [eq,bSum_append]
    simp [s,blueCount_append]
    omega
  · have ef : edges u p=edges u a++edges o c++edges o b := by
      rw [eq,List.append_assoc,Trace.edges_append ha (c++b),Trace.edges_append hc.2.1 b]
      simp [List.append_assoc]
    have es : edges u s=edges u U.base++edges o c++edges o V.base := by
      unfold s
      rw [List.append_assoc,Trace.edges_append U.baseTrace (c++V.base),Trace.edges_append hc.2.1 V.base]
      simp [List.append_assoc]
    rw [ef,es]
    unfold edgeFamily
    simp only [List.flatMap_append]
    have pu := U.edgeFlow
    have pv := V.edgeFlow
    have p₁ : (edges u a++edges o c++edges o b).Perm
        ((edges u U.base++edgeFamily U.circles)++edges o c++(edges o V.base++edgeFamily V.circles)) :=
      (pu.append_right (edges o c)).append pv
    -- move U's removed circle flow past the preserved anchor and tail.
    have p₂ : ((edges u U.base++edgeFamily U.circles)++edges o c++(edges o V.base++edgeFamily V.circles)).Perm
        (edges u U.base++edges o c++edges o V.base++(edgeFamily U.circles++edgeFamily V.circles)) := by
      have swap : (edgeFamily U.circles++(edges o c++edges o V.base)).Perm
          ((edges o c++edges o V.base)++edgeFamily U.circles) := List.perm_append_comm
      simpa only [List.append_assoc] using (swap.append_left (edges u U.base)).append_right (edgeFamily V.circles)
    exact p₁.trans (by simpa only [edgeFamily] using p₂)
  · intro v hv
    apply List.mem_cons_of_mem
    simp [s,vertices_append,List.mem_append]
    tauto

theorem local_all_circles_meet {R : Finset (Fin n)} {u w : Fin n} {p : List (Step n)}
    (A : LocalAnchor G R u w p) (pack : RegionPackingOne (G := G) R) :
    ∀ C : Circle G, CircleRegion R C → ∃ z∈vertices C.trace,z∈u::vertices A.base := by
  intro C hC
  obtain ⟨z,hz,hzc⟩ := pack A.anchor C A.anchorRegion hC
  exact ⟨z,hzc,A.visitsAnchor z hz⟩

/-- Exact W2 two-block budget, for already isolated physical SCC blocks
and fixed actual prefix, between-component trace and suffix. The outside
count condition is stated explicitly (it is the finite condensation
distinct-outside-state budget); no new edge or input is invented. -/
theorem two_local_join {u x y z t w : Fin n} {pre p mid q suf : List (Step n)}
    {RX RY : Finset (Fin n)}
    (hpre : Trace G u pre x) (hmid : Trace G y mid z) (hsuf : Trace G t suf w)
    (X : LocalAnchor G RX x y p) (Y : LocalAnchor G RY z t q)
    (_disjointBudget : RX.card+RY.card≤n)
    (outsideBudget : pre.length+mid.length+suf.length+RX.card+RY.card≤n+1) :
    ∃ b, Trace G u b w ∧ b.length+1≤3*n+1 ∧
      redCount (pre++p++mid++q++suf)=redCount b+rSum (X.rest++Y.rest) ∧
      blueCount (pre++p++mid++q++suf)=blueCount b+bSum (X.rest++Y.rest) := by
  let b := pre++X.base++mid++Y.base++suf
  have hX := X.small
  have hY := Y.small
  have rX := X.redExact
  have rY := Y.redExact
  have bX := X.blueExact
  have bY := Y.blueExact
  refine ⟨b,((((hpre.append X.actual).append hmid).append Y.actual).append hsuf),?_,?_,?_⟩
  · simp [b]; omega
  · rw [rSum_append]
    simp [b]; omega
  · rw [bSum_append]
    simp [b]; omega

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.base_region
#print axioms ILR.G2Jan01.K2Skeleton.scc_region_pack
#print axioms ILR.G2Jan01.K2Skeleton.compress_local
#print axioms ILR.G2Jan01.K2Skeleton.local_all_circles_meet
#print axioms ILR.G2Jan01.K2Skeleton.two_local_join

