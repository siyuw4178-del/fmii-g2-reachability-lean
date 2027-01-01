import G2Jan01K2SccMaximal

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

def oneExterior (u : Fin n) (pre suf : List (Step n)) : List (Fin n) :=
  (u::vertices pre).dropLast++vertices suf

structure OneSccCut (G : Graph n) (a u w : Fin n) (original : List (Step n)) where
  enter : Fin n
  exit : Fin n
  pre : List (Step n)
  block : List (Step n)
  suf : List (Step n)
  split : original=pre++block++suf
  preTrace : Trace G u pre enter
  blockTrace : Trace G enter block exit
  sufTrace : Trace G exit suf w
  region : InRegion (component G a) enter block
  outside : ∀ z∈oneExterior u pre suf,¬SameSCC G a z

/-- Maximal one-SCC visit, preserving actual fixed input-state and exterior. -/
theorem maximal_one_scc_cut {a u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (hit : ∃ z∈u::vertices p, SameSCC G a z) :
    Nonempty (OneSccCut G a u w p) := by
  obtain ⟨x,pre,tail,e,hpre,ht,hx,bef⟩ := Trace.first_hit h (SameSCC G a) hit
  obtain ⟨y,P,suf,e',hP,hs,hy,aft⟩ := Trace.last_hit ht (SameSCC G a) ⟨x,by simp,hx⟩
  refine ⟨⟨x,y,pre,P,suf,by rw [e,e',List.append_assoc],hpre,hP,hs,?_,?_⟩⟩
  · exact fun z hz => (component_mem _ _).2 (Trace.scc_inside hP hx hy z hz)
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact bef z h
    · exact aft z h

theorem OneSccCut.exterior_sublist {a u w : Fin n} {p : List (Step n)}
    (C : OneSccCut G a u w p) :
    (oneExterior u C.pre C.suf).Sublist (u::vertices p) := by
  have h₁ := (List.dropLast_sublist (u::vertices C.pre)).append (List.nil_sublist (vertices C.block))
  have h₂ := h₁.append (List.Sublist.refl (vertices C.suf))
  have hs : (oneExterior u C.pre C.suf).Sublist (u::vertices (C.pre++C.block++C.suf)) := by
    simpa [oneExterior] using h₂
  exact Eq.mp (congrArg (fun l => (oneExterior u C.pre C.suf).Sublist (u::vertices l)) C.split.symm) hs

theorem one_exterior_length (u : Fin n) (pre suf : List (Step n)) :
    (oneExterior u pre suf).length=pre.length+suf.length := by
  simp [oneExterior]

theorem OneSccCut.budget {a u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (C : OneSccCut G a u w p)
    (acyc : ∀ z∈oneExterior u C.pre C.suf, ¬HasClosed G z) :
    C.pre.length+C.suf.length+(component G a).card≤n := by
  classical
  let E := oneExterior u C.pre C.suf
  have nd := acyclic_sublist_nodup h E C.exterior_sublist acyc
  have dj : Disjoint E.toFinset (component G a) := Finset.disjoint_left.mpr
    (fun z hz hc => C.outside z (List.mem_toFinset.mp hz) ((component_mem _ _).1 hc))
  have card := Finset.card_le_card (show E.toFinset ∪ component G a ⊆ Finset.univ from fun z _ => Finset.mem_univ z)
  rw [Finset.card_union_of_disjoint dj,List.toFinset_card_of_nodup nd] at card
  have ec := one_exterior_length u C.pre C.suf
  change E.length=C.pre.length+C.suf.length at ec
  simpa only [Finset.card_univ,Fintype.card_fin,ec] using card

theorem hasClosed_circle_component {z : Fin n} (hc : HasClosed G z) :
    ∃ C : Circle G, SameSCC G C.root z := by
  obtain ⟨p,hp,hpos⟩ := hc
  have nd : ¬(z::vertices p).Nodup := fun h => (List.nodup_cons.mp h).1 (Trace.end_in_dest hp hpos)
  obtain ⟨a,c,b,o,_,ha,hc,hb⟩ := hp.extract_simple_cycle nd
  exact ⟨⟨o,c,hc⟩,⟨⟨b,hb⟩,⟨a,ha⟩⟩⟩

def AllCyclesIn (G : Graph n) (a : Fin n) : Prop :=
  ∀ C : Circle G, SameSCC G a C.root

theorem outside_one_scc_acyclic {a z : Fin n} (all : AllCyclesIn G a) (out : ¬SameSCC G a z) :
    ¬HasClosed G z := by
  intro hc
  obtain ⟨C,hC⟩ := hasClosed_circle_component hc
  exact out (same_trans (all C) hC)

/-- Single cyclic SCC: the exact original outside-state count derived from
global original circles, not the target's used edges. -/
theorem one_scc_budgeted {a u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (all : AllCyclesIn G a)
    (hit : ∃ z∈u::vertices p, SameSCC G a z) :
    ∃ C : OneSccCut G a u w p, C.pre.length+C.suf.length+(component G a).card≤n := by
  obtain ⟨C⟩ := maximal_one_scc_cut h hit
  exact ⟨C,C.budget h (fun z hz => outside_one_scc_acyclic all (C.outside z hz))⟩

/-- Full graph has two cyclic SCCs; a route hitting exactly one still has
the genuine acyclic-exterior budget and region-wide packing-one. -/
theorem two_scc_only_one_hit {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (pack : PackingAtMostTwo G) (A B : Circle G)
    (dist : ¬SameSCC G A.root B.root)
    (hit : ∃ z∈u::vertices p,SameSCC G A.root z)
    (miss : ∀ z∈u::vertices p,¬SameSCC G B.root z) :
    ∃ C : OneSccCut G A.root u w p, C.pre.length+C.suf.length+(component G A.root).card≤n ∧
       RegionPackingOne (G := G) (component G A.root) := by
  obtain ⟨C⟩ := maximal_one_scc_cut h hit
  refine ⟨C,C.budget h ?_,scc_region_pack pack A B dist _ (fun z hz => (component_mem _ _).1 hz)⟩
  intro z hz
  exact outside_two_scc_acyclic pack A B dist z (C.outside z hz) (miss z (C.exterior_sublist.subset hz))

/-- The literal two-block decomposition now derives its required budgets
and packing premises from the full original graph, using no assumed cut. -/
theorem two_scc_budgeted {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (pack : PackingAtMostTwo G) (A B : Circle G)
    (dist : ¬SameSCC G A.root B.root)
    (hitA : ∃ z∈u::vertices p,SameSCC G A.root z)
    (hitB : ∃ z∈u::vertices p,SameSCC G B.root z) :
    (∃ C : SccCut G A.root B.root u w p,
      (component G A.root).card+(component G B.root).card≤n ∧
      C.pre.length+C.mid.length+C.suf.length+(component G A.root).card+(component G B.root).card≤n+1)
    ∨
    (∃ C : SccCut G B.root A.root u w p,
      (component G B.root).card+(component G A.root).card≤n ∧
      C.pre.length+C.mid.length+C.suf.length+(component G B.root).card+(component G A.root).card≤n+1) := by
  rcases maximal_two_scc_cut h dist hitA hitB with hc|hc
  · obtain ⟨C⟩ := hc
    have h' := h
    rw [C.split] at h'
    exact Or.inl ⟨C,outside_budget_from_original h' pack A B dist _ _ (component_mem _) (component_mem _)
      C.outside C.middlePos⟩
  · obtain ⟨C⟩ := hc
    have h' := h
    rw [C.split] at h'
    exact Or.inr ⟨C,outside_budget_from_original h' pack B A (fun e => dist (same_symm e)) _ _
      (component_mem _) (component_mem _) C.outside C.middlePos⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.maximal_one_scc_cut
#print axioms ILR.G2Jan01.K2Skeleton.OneSccCut.budget
#print axioms ILR.G2Jan01.K2Skeleton.one_scc_budgeted
#print axioms ILR.G2Jan01.K2Skeleton.two_scc_only_one_hit
#print axioms ILR.G2Jan01.K2Skeleton.two_scc_budgeted

