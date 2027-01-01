import G2Jan01W1RootVector

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

theorem insert_vector_loop {x y r : Fin n} {p q : List (Step n)}
    (tr : Trace G x p y) (loop : Trace G r q r) (seen : r∈x::vertices p) :
    ∃ w,Trace G x w y ∧
      w.length=p.length+q.length ∧
      inc (circleVector w)=plus (inc (circleVector p)) (inc (circleVector q)) ∧
      (∀ z∈x::vertices p,z∈x::vertices w) ∧ (∀ z∈r::vertices q,z∈x::vertices w) := by
  obtain ⟨a,b,eq,ha,hb⟩ := tr.split_at_vertex seen
  refine ⟨a++q++b,(ha.append loop).append hb,?_,?_,?_,?_⟩
  · rw [eq]; simp only [List.length_append]; omega
  · rw [eq]; simp only [vec_append]
    ext <;> simp [plus] <;> omega
  · intro z hz
    rw [eq] at hz
    simp only [List.mem_cons,vertices_append,List.mem_append] at hz ⊢
    tauto
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have hr := Trace.endpoint_in_seen ha
      simp only [List.mem_cons,vertices_append,List.mem_append] at hr ⊢
      tauto
    · simp only [List.mem_cons,vertices_append,List.mem_append]
      tauto

/-- Every circle of the chosen true route belongs to some SCC visited
by its originating true path. The SCC is the literal route graph's
component, not just an abstract graph label. -/
theorem route_circle_seen_scc {seed : Fin n} {path : List (Step n)}
    (C : Circle (routeGraph G seed path)) :
    ∃ z∈seed::vertices path,SameSCC (routeGraph G seed path) z C.root := by
  have rootSeen : ∃ z∈seed::vertices path,SameSCC G C.root z := by
    rcases C with ⟨r,q,cyc⟩
    cases q with
    | nil => have h := cyc.1; simp at h
    | cons hd rest =>
      rcases hd with ⟨c,v⟩
      have tr := cyc.2.1
      cases tr with
      | cons e tail =>
        have keep := ((routeGraph_spec G seed path c r v).mp e).2
        rcases keep with he|he
        · exact he.2
        · exact ⟨r,edge_source_seen he,same_refl _⟩
  obtain ⟨z,hz,same⟩ := rootSeen
  have full := routeGraph_full G seed path C.root C.trace C.simple.2.1 C.simple.1
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := same
  refine ⟨z,hz,?_,?_⟩
  · exact ⟨b,complete_component_trace full (show SameSCC G C.root z from ⟨⟨a,ha⟩,⟨b,hb⟩⟩) (same_refl _) hb⟩
  · exact ⟨a,complete_component_trace full (same_refl _) (show SameSCC G C.root z from ⟨⟨a,ha⟩,⟨b,hb⟩⟩) ha⟩

theorem route_base_covers {seed y : Fin n} {path : List (Step n)}
    (D : Decomposition (routeGraph G seed path) seed y path)
    (C : Circle (routeGraph G seed path)) :
    ∃ z∈seed::vertices D.base,SameSCC (routeGraph G seed path) z C.root := by
  obtain ⟨z,hz,same⟩ := route_circle_seen_scc C
  rcases (D.support z).mp hz with h|⟨A,hA,hz⟩
  · exact ⟨z,h,same⟩
  · obtain ⟨r,hr,s⟩ := removed_circle_scc_anchor D A hA
    exact ⟨r,hr,same_trans s (same_trans (circle_state_same A z hz) same)⟩

theorem loop_to_anchor {a b : Fin n} (same : SameSCC G a b) :
    ∃ p,Trace G a p a ∧ b∈a::vertices p ∧ p.length≤2*n := by
  obtain ⟨h1,_,l1⟩ := shortPath_budget (same_refl a) same
  obtain ⟨h2,_,l2⟩ := shortPath_budget same (same_refl a)
  refine ⟨shortPath G a b++shortPath G b a,h1.append h2,?_,?_⟩
  · have h := Trace.endpoint_in_seen h1
    simp only [List.mem_cons,vertices_append,List.mem_append] at h ⊢
    tauto
  · have size : (component G a).card≤n := by simpa using Finset.card_le_card (Finset.subset_univ (component G a))
    simp only [List.length_append]
    omega

structure AnchoredRef (R : Graph n) (x y : Fin n) (old : List (Step n)) (A B : Circle R) where
    base : List (Step n)
    actual : Trace R x base y
    short : base.length+1≤5*n
    hitA : A.root∈x::vertices base
    hitB : B.root∈x::vertices base
    cover : ∀ C : Circle R,∃ r∈x::vertices base,SameSCC R r C.root
    signed : minus (inc (circleVector old)) (inc (circleVector base))∈Gamma R Finset.univ

/-- Actual reference for a genuine hit. Each cyclic SCC has a retained
root, the two true extreme cycle roots are physically visited, and
old minus reference is in the exact signed original route cycle lattice.
This keeps all original crossings without a separate assumed route
skeleton, and costs at most 5n including the input head. -/
theorem actual_anchored_reference {x y : Fin n} {old : List (Step n)}
    (tr : Trace G x old y) (A B : Circle (routeGraph G x old)) :
    Nonempty (AnchoredRef (routeGraph G x old) x y old A B) := by
  let R := routeGraph G x old
  have trR := routeGraph_trace tr
  obtain ⟨D⟩ := decompose trR
  have cover := route_base_covers D
  obtain ⟨a,ha,sa⟩ := cover A
  obtain ⟨b,hb,sb⟩ := cover B
  obtain ⟨p,hp,hitA,lp⟩ := loop_to_anchor sa
  obtain ⟨q,hq,hitB,lq⟩ := loop_to_anchor sb
  obtain ⟨r,hr,lr,vr,keepR,seenR⟩ := insert_vector_loop D.baseTrace hp ha
  obtain ⟨s,hs,ls,vs,keepS,seenS⟩ := insert_vector_loop hr hq (keepR b hb)
  refine ⟨⟨s,hs,?_,keepS _ (seenR _ hitA),seenS _ hitB,?_,?_⟩⟩
  · have le := nodup_length_le_fin D.baseNodup
    have e : D.base.length+1≤n := by simpa [Nat.add_comm] using le
    omega
  · intro C
    obtain ⟨z,hz,sz⟩ := cover C
    exact ⟨z,keepS _ (keepR _ hz),sz⟩
  · have gamma1 := sum_cycles_gamma (S:=Finset.univ) D.circles (by simp [CircleRegion])
    have gamma2 := closed_walk_gamma (S:=Finset.univ) hp (by simp [InRegion])
    have gamma3 := closed_walk_gamma (S:=Finset.univ) hq (by simp [InRegion])
    have mass : inc (circleVector old)=plus (inc (circleVector D.base)) (inc (rSum D.circles,bSum D.circles)) := by
      ext <;> simp [circleVector,inc,plus,D.exactRed,D.exactBlue,Int.ofNat_add]
    rw [mass,vs,vr]
    have eq : minus (plus (inc (circleVector D.base)) (inc (rSum D.circles,bSum D.circles)))
      (plus (plus (inc (circleVector D.base)) (inc (circleVector p))) (inc (circleVector q))) =
      inc (rSum D.circles,bSum D.circles)-inc (circleVector p)-inc (circleVector q) := by
        ext <;> simp [plus,minus] <;> omega
    rw [eq]
    exact (Gamma R Finset.univ).sub_mem ((Gamma R Finset.univ).sub_mem gamma1 gamma2) gamma3

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_anchored_reference
#print axioms ILR.G2Jan01.W1.route_base_covers
#print axioms ILR.G2Jan01.W1.insert_vector_loop
