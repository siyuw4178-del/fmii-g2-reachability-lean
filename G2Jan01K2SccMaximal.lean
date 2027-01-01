import G2Jan01K2SccCut

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

/-- Two different genuine SCCs cannot share any state. -/
theorem no_other_component {a b z : Fin n} (dist : ¬SameSCC G a b)
    (ha : SameSCC G a z) : ¬SameSCC G b z :=
  fun hb => dist (same_trans ha (same_symm hb))

noncomputable def component (G : Graph n) (a : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (SameSCC G a)

theorem component_mem (a z : Fin n) : z∈component G a ↔ SameSCC G a z := by
  classical simp [component]

theorem dropLast_from_cons {α : Type} {x : α} {l : List α} :
    l.dropLast ⊆ (x::l).dropLast := by
  cases l with
  | nil => simp
  | cons a as => intro z hz; exact List.mem_cons_of_mem _ hz

structure SccCut (G : Graph n) (a b u w : Fin n) (original : List (Step n)) where
  enterA : Fin n
  exitA : Fin n
  enterB : Fin n
  exitB : Fin n
  pre : List (Step n)
  blockA : List (Step n)
  mid : List (Step n)
  blockB : List (Step n)
  suf : List (Step n)
  split : original=pre++blockA++mid++blockB++suf
  preTrace : Trace G u pre enterA
  aTrace : Trace G enterA blockA exitA
  middleTrace : Trace G exitA mid enterB
  bTrace : Trace G enterB blockB exitB
  sufTrace : Trace G exitB suf w
  regionA : InRegion (component G a) enterA blockA
  regionB : InRegion (component G b) enterB blockB
  middlePos : 0<mid.length
  outside : ∀ z∈exterior u pre mid suf, z∉component G a ∧ z∉component G b

/-- The first union hit picks the order. Last A then first/last B produces
the actual maximal contiguous SCC blocks, using no invented edges. -/
theorem ordered_scc_cut {a b u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (dist : ¬SameSCC G a b)
    {x : Fin n} {pre tail : List (Step n)}
    (eq0 : p=pre++tail) (hp : Trace G u pre x) (ht : Trace G x tail w)
    (hx : SameSCC G a x)
    (before : ∀ z∈(u::vertices pre).dropLast, ¬(SameSCC G a z ∨ SameSCC G b z))
    (bHit : ∃ z∈u::vertices p, SameSCC G b z) :
    Nonempty (SccCut G a b u w p) := by
  obtain ⟨y,P,afterA,eA,hP,hAfterA,hy,noA⟩ :=
    Trace.last_hit ht (SameSCC G a) ⟨x,by simp,hx⟩
  have onlyA := Trace.scc_inside hP hx hy
  obtain ⟨z,hz,hzb⟩ := bHit
  have afterBHit : ∃ z∈y::vertices afterA,SameSCC G b z := by
    have hz' : z∈u::vertices pre ∨ z∈vertices P ∨ z∈vertices afterA := by
      rw [eq0,eA] at hz
      simpa [vertices_append,List.mem_cons,List.mem_append,or_assoc] using hz
    rcases hz' with hpz|hpz|hpz
    · rw [Trace.seen_split_end hp] at hpz
      rcases List.mem_append.mp hpz with hpre|he
      · exact False.elim (before z hpre (Or.inr hzb))
      · simp at he
        subst z
        exact False.elim (no_other_component dist hx hzb)
    · exact False.elim (no_other_component dist (onlyA z (List.mem_cons_of_mem _ hpz)) hzb)
    · exact ⟨z,List.mem_cons_of_mem _ hpz,hzb⟩
  obtain ⟨z1,mid,afterB,eB,hMid,hAfterB,hz1,beforeB⟩ :=
    Trace.first_hit hAfterA (SameSCC G b) afterBHit
  obtain ⟨t,Q,suf,eQ,hQ,hSuf,htB,noB⟩ :=
    Trace.last_hit hAfterB (SameSCC G b) ⟨z1,by simp,hz1⟩
  have noA_mid : ∀ z∈vertices mid, ¬SameSCC G a z := by
    intro z hz
    apply noA z
    rw [eB,vertices_append]
    exact List.mem_append_left _ hz
  have noA_suf : ∀ z∈vertices suf, ¬SameSCC G a z := by
    intro z hz
    apply noA z
    rw [eB,eQ,vertices_append,vertices_append]
    exact List.mem_append_right _ (List.mem_append_right _ hz)
  have midPos : 0<mid.length := by
    by_contra hm
    have he : mid=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he] at hMid
    cases hMid
    exact no_other_component dist hy hz1
  refine ⟨⟨x,y,z1,t,pre,P,mid,Q,suf,?_,hp,hP,hMid,hQ,hSuf,?_,?_,midPos,?_⟩⟩
  · rw [eq0,eA,eB,eQ]
    simp [List.append_assoc]
  · exact fun z hz => (component_mem _ _).2 (onlyA z hz)
  · exact fun z hz => (component_mem _ _).2 (Trace.scc_inside hQ hz1 htB z hz)
  · intro z hz
    simp only [exterior,List.mem_append] at hz
    rw [component_mem,component_mem]
    rcases hz with (hpre|hm)|hs
    · exact ⟨fun ha => before z hpre (Or.inl ha),fun hb => before z hpre (Or.inr hb)⟩
    · exact ⟨noA_mid z (List.dropLast_sublist _ |>.subset hm),
        beforeB z (dropLast_from_cons hm)⟩
    · exact ⟨noA_suf z hs,noB z hs⟩

/-- No hidden order premise: the arbitrary real trace is split in whichever
order its two genuine SCCs occur. Both blocks contain their full maximal
original visit and the exterior avoids both SCCs. -/
theorem maximal_two_scc_cut {a b u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) (dist : ¬SameSCC G a b)
    (aHit : ∃ z∈u::vertices p, SameSCC G a z)
    (bHit : ∃ z∈u::vertices p, SameSCC G b z) :
    Nonempty (SccCut G a b u w p) ∨ Nonempty (SccCut G b a u w p) := by
  obtain ⟨z,hz,ha⟩ := aHit
  obtain ⟨x,pre,tail,eq,hpre,ht,hx,first⟩ :=
    Trace.first_hit h (fun z => SameSCC G a z ∨ SameSCC G b z) ⟨z,hz,Or.inl ha⟩
  rcases hx with hx|hx
  · exact Or.inl (ordered_scc_cut h dist eq hpre ht hx first bHit)
  · exact Or.inr (ordered_scc_cut h (fun hh => dist (same_symm hh)) eq hpre ht hx
      (fun z hz hh => first z hz hh.symm) ⟨z,hz,ha⟩)

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.ordered_scc_cut
#print axioms ILR.G2Jan01.K2Skeleton.maximal_two_scc_cut

