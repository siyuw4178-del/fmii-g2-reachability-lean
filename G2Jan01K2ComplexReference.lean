import G2Jan01K2UsedSupport

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n}

/-- All circles in the region remain original G circles. The region
membership follows from actual SCC reachability of every cycle vertex. -/
theorem all_circle_region {a : Fin n} (all : AllCyclesIn G a) (C : Circle G) :
    CircleRegion (component G a) C := by
  intro z hz
  exact (component_mem _ _).2 (same_trans (all C) (circle_state_same C z hz))

structure ComplexReference (G : Graph n) (a u w : Fin n) (p : List (Step n))
    (C : OneSccCut G a u w p) where
  localPath : List (Step n)
  path : List (Step n)
  localTrace : Trace G C.enter localPath C.exit
  fixedExterior : path=C.pre++localPath++C.suf
  actual : Trace G u path w
  small : path.length+1≤6*n
  everyCircleMeets : ∀ D : Circle G, RootMeets u path D
  positive : List (Circle G)
  negative : List (Circle G)
  positiveInside : ∀ D∈positive, CircleRegion (component G a) D
  negativeInside : ∀ D∈negative, CircleRegion (component G a) D
  latticeR : (redCount p : Int)-redCount path=(rSum positive : Int)-rSum negative
  latticeB : (blueCount p : Int)-blueCount path=(bSum positive : Int)-bSum negative

/-- W2b §2 true reference from an arbitrary target's maximal SCC visit.
Retains the original exterior edges and input-state/end-state. All original
circle directions can be added to the reference; original-reference is
only a signed true-circle combination, not an assumed nonnegative one. -/
theorem complex_reference {a u w : Fin n} {p : List (Step n)}
    (C : OneSccCut G a u w p)
    (budget : C.pre.length+C.suf.length+(component G a).card≤n)
    (pack : PackingAtMostTwo G) (all : AllCyclesIn G a)
    (notOne : ¬RegionPackingOne (G := G) (component G a)) :
    Nonempty (ComplexReference G a u w p C) := by
  obtain ⟨A,B,hA,hB,disj⟩ := single_complex_anchors notOne
  have ha : SameSCC G a A.root := (component_mem _ _).1
    (hA _ (Trace.end_in_dest A.simple.2.1 A.simple.1))
  have hb : SameSCC G a B.root := (component_mem _ _).1
    (hB _ (Trace.end_in_dest B.simple.2.1 B.simple.1))
  have he : SameSCC G a C.enter := (component_mem _ _).1 (C.region _ (by simp))
  have hx : SameSCC G a C.exit := (component_mem _ _).1 (C.region _ (Trace.endpoint_in_seen C.blockTrace))
  obtain ⟨q,hq,ql,seenA,seenB,seen⟩ := two_anchor_reference pack A B disj C.enter C.exit
    (same_trans (same_symm he) ha).1 (same_trans (same_symm ha) hb).1 (same_trans (same_symm hb) hx).1
  obtain ⟨back,hback⟩ := (same_trans (same_symm hx) he).1
  obtain ⟨P,N,eqR,eqB⟩ := same_ends_lattice C.blockTrace hq hback
  let path := C.pre++q++C.suf
  have hn : 1≤(component G a).card := by
    exact Finset.card_pos.mpr ⟨a,(component_mem _ _).2 (same_refl a)⟩
  have meets (D : Circle G) : RootMeets u path D := by
    obtain ⟨z,hz, hseen⟩ := seen D
    refine ⟨z,?_,hz⟩
    rcases List.mem_cons.mp hseen with rfl|hm
    · have hm := Trace.endpoint_in_seen C.preTrace
      simp only [path,vertices_append,List.mem_cons,List.mem_append] at hm ⊢
      tauto
    · exact List.mem_cons_of_mem _ (by
        simp [path,vertices_append,List.mem_append]
        tauto)
  have er : redCount p = redCount C.pre + redCount C.block + redCount C.suf := by
    have hh := congrArg redCount C.split
    simpa [Nat.add_assoc] using hh
  have eb : blueCount p = blueCount C.pre + blueCount C.block + blueCount C.suf := by
    have hh := congrArg blueCount C.split
    simpa [Nat.add_assoc] using hh
  refine ⟨⟨q,path,hq,rfl,(C.preTrace.append hq).append C.sufTrace,?_,meets,P,N,
    (fun D _ => all_circle_region all D),(fun D _ => all_circle_region all D),?_,?_⟩⟩
  · simp [path]; omega
  · simp [path,er]; omega
  · simp [path,eb]; omega

/-- Any prescribed nonnegative list of actual original circles can be
physically inserted when the reference meets every one, even repeated. -/
theorem reference_builds_any {u : Fin n} {p : List (Step n)}
    (meet : ∀ C : Circle G, RootMeets u p C) (L : List (Circle G)) :
    Buildable u p L := by
  induction L using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton L C ih => exact add_root ih (meet C)

/-- Explicit all-list realization of the reference plus a nonnegative
true-period combination, still at original input/target. -/
theorem complex_reference_add {a u w : Fin n} {p : List (Step n)}
    {C : OneSccCut G a u w p} (R : ComplexReference G a u w p C)
    (L : List (Circle G)) :
    ∃ q, Trace G u q w ∧
      redCount q=redCount R.path+rSum L ∧ blueCount q=blueCount R.path+bSum L ∧
      (edges u q).Perm (edges u R.path++edgeFamily L) := by
  obtain ⟨q,hq,_,hr,hb,he⟩ := realize_buildable R.actual (reference_builds_any R.everyCircleMeets L)
  exact ⟨q,hq,hr,hb,he⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.complex_reference
#print axioms ILR.G2Jan01.K2Skeleton.complex_reference_add

