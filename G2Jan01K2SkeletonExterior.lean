
import G2Jan01K2SkeletonLocal
import Mathlib.Data.Fintype.Card

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

def HasClosed (G : Graph n) (u : Fin n) : Prop :=
  ∃ p : List (Step n), Trace G u p u ∧ 0<p.length

theorem outside_two_scc_acyclic (pack : PackingAtMostTwo G)
    (A B : Circle G) (hAB : ¬ SameSCC G A.root B.root) (v : Fin n)
    (hA : ¬SameSCC G A.root v) (hB : ¬SameSCC G B.root v) :
    ¬HasClosed G v := by
  rintro ⟨p,hp,hpos⟩
  have nd : ¬(v::vertices p).Nodup := fun h => (List.nodup_cons.mp h).1 (Trace.end_in_dest hp hpos)
  obtain ⟨a,c,b,o,eq,ha,hc,hb⟩ := hp.extract_simple_cycle nd
  let C : Circle G := ⟨o,c,hc⟩
  have he : SameSCC G C.root v := ⟨⟨b,hb⟩,⟨a,ha⟩⟩
  rcases (at_most_two_cyclic_components pack A B C).resolve_left hAB with h|h
  · exact hA (same_trans h he)
  · exact hB (same_trans h he)

noncomputable def noClosedB (G : Graph n) (v : Fin n) : Bool := by
  classical exact decide (¬HasClosed G v)

theorem noClosedB_spec (G : Graph n) (v : Fin n) : noClosedB G v=true ↔ ¬HasClosed G v := by
  classical simp [noClosedB]

/-- A genuinely acyclic state cannot reoccur anywhere in a true trace.
The source and the destination are included, even when the input walk
has no state edge. -/
theorem acyclic_filter_nodup {u v : Fin n} {p : List (Step n)}
    (h : Trace G u p v) :
    ((u::vertices p).filter (noClosedB G)).Nodup := by
  classical
  induction h with
  | nil => simp only [vertices,List.map_nil,List.filter_cons,List.filter_nil]; split <;> simp
  | @cons u v w color p he tail ih =>
    change ((u::v::vertices p).filter _).Nodup
    by_cases ac : ¬HasClosed G u
    · rw [List.filter_cons,(noClosedB_spec G u).2 ac]
      simp only [if_true]
      apply List.nodup_cons.mpr
      refine ⟨?_,ih⟩
      intro hu
      have hm : u∈v::vertices p := (List.mem_filter.mp hu).1
      obtain ⟨a,b,eq,ha,hb⟩ := tail.split_at_vertex hm
      exact ac ⟨(color,v)::a,Trace.cons he ha,by simp⟩
    · have hfalse : noClosedB G u=false := by
        cases e : noClosedB G u
        · rfl
        · exact False.elim (ac ((noClosedB_spec G u).1 e))
      rw [List.filter_cons,hfalse]
      exact ih

theorem acyclic_sublist_nodup {u v : Fin n} {p : List (Step n)} (h : Trace G u p v)
    (l : List (Fin n)) (sub : l.Sublist (u::vertices p))
    (acyc : ∀ x∈l,¬HasClosed G x) : l.Nodup := by
  classical
  let F := noClosedB G
  have hf : l.filter F=l := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact (noClosedB_spec G x).2 (acyc x hx)
  have subf := sub.filter F
  rw [hf] at subf
  exact List.Nodup.sublist subf (acyclic_filter_nodup h)

/-- Outside-state occurrences on the fixed route after taking maximal
local SCC blocks: the two block entrances are omitted, not re-counted. -/
def exterior (u : Fin n) (pre mid suf : List (Step n)) : List (Fin n) :=
  (u::vertices pre).dropLast ++ (vertices mid).dropLast ++ vertices suf

theorem exterior_sublist (u : Fin n) (pre p mid q suf : List (Step n)) :
    (exterior u pre mid suf).Sublist (u::vertices (pre++p++mid++q++suf)) := by
  unfold exterior
  simp only [vertices_append]
  change ((u::vertices pre).dropLast ++ (vertices mid).dropLast ++ vertices suf).Sublist
    ((u::vertices pre)++vertices p++vertices mid++vertices q++vertices suf)
  have h1 := (List.dropLast_sublist (u::vertices pre)).append (List.nil_sublist (vertices p))
  have h2 := (h1.append (List.dropLast_sublist (vertices mid))).append (List.nil_sublist (vertices q))
  simpa using h2.append (List.Sublist.refl (vertices suf))

theorem exterior_length (u : Fin n) (pre mid suf : List (Step n)) (hmid : 0<mid.length) :
    (exterior u pre mid suf).length+1=pre.length+mid.length+suf.length := by
  simp [exterior,vertices]
  omega

/-- The outside-state count used in W2's exact ≤3n+1 budget. Given
the actual SCC route cut at its maximal regions (the exterior avoids
both SCCs), distinctness is derived from original graph packing ≤2,
not assumed of arbitrary walk segments. -/
theorem outside_budget_from_original {u w : Fin n} {pre p mid q suf : List (Step n)}
    (trace : Trace G u (pre++p++mid++q++suf) w) (pack : PackingAtMostTwo G)
    (A B : Circle G) (dist : ¬SameSCC G A.root B.root)
    (RX RY : Finset (Fin n))
    (hx : ∀ v, v∈RX ↔ SameSCC G A.root v)
    (hy : ∀ v, v∈RY ↔ SameSCC G B.root v)
    (outer : ∀ v∈exterior u pre mid suf, v∉RX ∧ v∉RY)
    (middle : 0<mid.length) :
    RX.card+RY.card≤n ∧ pre.length+mid.length+suf.length+RX.card+RY.card≤n+1 := by
  classical
  let l := exterior u pre mid suf
  have ac (v : Fin n) (hv : v∈l) : ¬HasClosed G v :=
    outside_two_scc_acyclic pack A B dist v
      (fun h => (outer v hv).1 ((hx v).2 h)) (fun h => (outer v hv).2 ((hy v).2 h))
  have nd := acyclic_sublist_nodup trace l (exterior_sublist u pre p mid q suf) ac
  have dXY : Disjoint RX RY := Finset.disjoint_left.mpr (fun v ha hb =>
    dist (same_trans ((hx v).1 ha) (same_symm ((hy v).1 hb))))
  have dE : Disjoint (RX∪RY) l.toFinset := Finset.disjoint_left.mpr (fun v hv he => by
    have ho := outer v (List.mem_toFinset.mp he)
    rcases Finset.mem_union.mp hv with h | h
    · exact ho.1 h
    · exact ho.2 h)
  have count : ((RX∪RY)∪l.toFinset).card≤n := by
    have h := Finset.card_le_card (show ((RX∪RY)∪l.toFinset) ⊆ Finset.univ from fun x _ => Finset.mem_univ x)
    simpa using h
  rw [Finset.card_union_of_disjoint dE,Finset.card_union_of_disjoint dXY,List.toFinset_card_of_nodup nd] at count
  have e := exterior_length u pre mid suf middle
  change l.length+1=pre.length+mid.length+suf.length at e
  omega

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.outside_two_scc_acyclic
#print axioms ILR.G2Jan01.K2Skeleton.acyclic_sublist_nodup
#print axioms ILR.G2Jan01.K2Skeleton.outside_budget_from_original

