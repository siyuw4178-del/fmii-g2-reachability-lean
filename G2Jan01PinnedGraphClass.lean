
import G2Jan01PinnedFVSUpper
import G2Jan01PinnedChooseGraph

namespace ILR.G2Pinned.Design.Routing
variable {J : Design} (S : J.Routing)
open ILR.G2Jan01

structure Cycle (G : ILR.Graph n) where
  start : Fin n
  steps : List (Step n)
  simple : SimpleCycle G start steps

def FilledPacking (G : ILR.Graph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Cycle G, ∀ i j, i≠j → ∀ v ∈ vertices (f i).steps, v ∉ vertices (f j).steps

def componentV : S.V → Option (Option (Fin J.q))
  | .core .c0 | .core .c1 => some none
  | .core (.flower j _) => some (some j)
  | _ => none
noncomputable def component (v : Fin S.stateSize) := S.componentV (S.labelsV.ofFin v)

noncomputable def bouquetVertex (i : Fin J.q) (v : J.Flower i) : Fin S.stateSize :=
  S.labelsV.toFin (.core (.flower i v))

theorem bouquet_component (i : Fin J.q) (v : J.Flower i) :
    S.component (S.bouquetVertex i v)=some (some i) := by
  unfold component bouquetVertex
  rw [S.labelsV.from_to]
  rfl

theorem bouquet_red_lit {i : Fin J.q} {v w : J.Flower i} (h : BNode.red v w) :
    S.exactGraph.red (S.bouquetVertex i v) (S.bouquetVertex i w)=true := by
  apply (graphOf_red _ _ _ _ _).2
  change S.layout.Red (S.labelsV.ofFin (S.labelsV.toFin (.core (.flower i v))))
    (S.labelsV.ofFin (S.labelsV.toFin (.core (.flower i w))))
  rw [S.labelsV.from_to,S.labelsV.from_to]
  exact .stay (.flower h)

theorem bouquet_blue_lit {i : Fin J.q} {v w : J.Flower i} (h : BNode.blue v w) :
    S.exactGraph.blue (S.bouquetVertex i v) (S.bouquetVertex i w)=true := by
  apply (graphOf_blue _ _ _ _ _).2
  change S.layout.Blue (S.labelsV.ofFin (S.labelsV.toFin (.core (.flower i v))))
    (S.labelsV.ofFin (S.labelsV.toFin (.core (.flower i w))))
  rw [S.labelsV.from_to,S.labelsV.from_to]
  exact .stay (.flower h)

theorem bouquet_trace {i : Fin J.q} {v w : J.Flower i} {x y : Nat}
    (h : Path BNode.red BNode.blue v x y w) :
    ∃ p : List (Step S.stateSize), Trace S.exactGraph (S.bouquetVertex i v) p (S.bouquetVertex i w) ∧
      p.length=x+y ∧ ∀ z∈vertices p, S.component z=some (some i) := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl,by simp [vertices]⟩
  | @red x y u w _ hstep ih =>
    obtain ⟨p,hp,hlen,hcomp⟩ := ih
    refine ⟨p++[(true,S.bouquetVertex i w)],hp.append (.cons (S.bouquet_red_lit hstep) (.nil _)),?_,?_⟩
    · simp [hlen]; omega
    · intro z hz
      rw [vertices_append] at hz
      rcases List.mem_append.mp hz with hz' | hz'
      · exact hcomp z hz'
      · simp [vertices] at hz'
        subst z
        exact S.bouquet_component _ _
  | @blue x y u w _ hstep ih =>
    obtain ⟨p,hp,hlen,hcomp⟩ := ih
    refine ⟨p++[(false,S.bouquetVertex i w)],hp.append (.cons (S.bouquet_blue_lit hstep) (.nil _)),?_,?_⟩
    · simp [hlen]; omega
    · intro z hz
      rw [vertices_append] at hz
      rcases List.mem_append.mp hz with hz' | hz'
      · exact hcomp z hz'
      · simp [vertices] at hz'
        subst z
        exact S.bouquet_component _ _

theorem component_cycle (i : Option (Fin J.q)) :
    ∃ C : Cycle S.exactGraph, ∀ v∈vertices C.steps, S.component v=some i := by
  cases i with
  | none =>
    let c0 := S.labelsV.toFin (.core .c0)
    let c1 := S.labelsV.toFin (.core .c1)
    have h0 : S.exactGraph.red c0 c1=true := by
      apply (graphOf_red _ _ _ _ _).2
      change S.layout.Red (S.labelsV.ofFin c0) (S.labelsV.ofFin c1)
      simp only [c0,c1,S.labelsV.from_to]
      exact .stay .clock
    have h1 : S.exactGraph.blue c1 c0=true := by
      apply (graphOf_blue _ _ _ _ _).2
      change S.layout.Blue (S.labelsV.ofFin c1) (S.labelsV.ofFin c0)
      simp only [c0,c1,S.labelsV.from_to]
      exact .stay .lap
    have dist : c0≠c1 := fun e => by cases S.labelsV.inj e
    refine ⟨⟨c0,[(true,c1),(false,c0)],⟨by simp,.cons h0 (.cons h1 (.nil _)),?_⟩⟩,?_⟩
    · simp [vertices,Ne.symm dist]
    · intro v hv
      simp [vertices] at hv
      rcases hv with rfl | rfl <;> simp [component,c0,c1,S.labelsV.from_to,componentV]
  | some i =>
    have p := @BNode.genuine_U_cycle (J.a i) (J.r i) (J.b i) (J.ha i)
    obtain ⟨l,hp,hlen,hcomp⟩ := S.bouquet_trace p
    have hn : 0<l.length := by have := J.ha i; omega
    have endMem := nonempty_end_in_destinations hp hn
    have nd : ¬(S.bouquetVertex i .hub :: vertices l).Nodup := fun hn' =>
      (List.nodup_cons.mp hn').1 endMem
    obtain ⟨a,c,b,x,eq,ha,hc,hb⟩ := hp.extract_simple_cycle nd
    refine ⟨⟨x,c,hc⟩,?_⟩
    intro v hv
    apply hcomp
    rw [eq,vertices_append,vertices_append]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hv)))

noncomputable def chosenCycle (i : Option (Fin J.q)) : Cycle S.exactGraph :=
  Classical.choose (S.component_cycle i)
theorem chosen_component (i : Option (Fin J.q)) (v : Fin S.stateSize)
    (hv : v∈vertices (S.chosenCycle i).steps) : S.component v=some i :=
  Classical.choose_spec (S.component_cycle i) v hv

theorem packed_upper {k : Nat} (p : FilledPacking S.exactGraph k) : k≤J.q+1 := by
  classical
  obtain ⟨f,hf⟩ := p
  have each (i : Fin k) : ∃ v, v∈S.marks ∧ v∈vertices (f i).steps :=
    S.marks_feedback (f i).start (f i).steps (f i).simple
  let g (i : Fin k) : ↥S.marks := ⟨Classical.choose (each i),(Classical.choose_spec (each i)).1⟩
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    have hi : (g i).val ∈ vertices (f i).steps := (Classical.choose_spec (each i)).2
    have hj : (g i).val ∈ vertices (f j).steps := by
      rw [e]
      exact (Classical.choose_spec (each j)).2
    exact hf i j ne _ hi hj
  have le := Fintype.card_le_of_injective g inj
  simpa [Fintype.card_coe,S.marks_card] using le

theorem packed_attained : FilledPacking S.exactGraph (J.q+1) := by
  let e : Option (Fin J.q) ≃ Fin (J.q+1) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => S.chosenCycle (e.symm i),?_⟩
  intro i j ne z hi hj
  have hi' := S.chosen_component _ _ hi
  have hj' := S.chosen_component _ _ hj
  have he := Option.some.inj (hi'.symm.trans hj')
  exact ne (e.symm.injective he)

theorem feedback_lower (H : Finset (Fin S.stateSize)) (h : Feedback S.exactGraph H) :
    J.q+1 ≤ H.card := by
  classical
  have each (i : Option (Fin J.q)) : ∃ v, v∈H ∧ v∈vertices (S.chosenCycle i).steps :=
    h _ _ (S.chosenCycle i).simple
  let g (i : Option (Fin J.q)) : ↥H := ⟨Classical.choose (each i),(Classical.choose_spec (each i)).1⟩
  have inj : Function.Injective g := by
    intro i j he
    have hi := S.chosen_component i (g i).val (Classical.choose_spec (each i)).2
    have hj := S.chosen_component j (g j).val (Classical.choose_spec (each j)).2
    rw [he] at hi
    exact Option.some.inj (hi.symm.trans hj)
  have hle := Fintype.card_le_of_injective g inj
  simpa [Fintype.card_coe] using hle

theorem fvs_attained : ∃ H : Finset (Fin S.stateSize), H.card=J.q+1 ∧ Feedback S.exactGraph H :=
  ⟨S.marks,S.marks_card,S.marks_feedback⟩

/-- The rank-one antichain test on original ILR.Walk. This states a
stronger sufficient condition: all nontrivial rank-at-most-one SCCs
contain only the original clock states and are mutually reachable. -/
def Reach (G : ILR.Graph n) (u v : Fin n) : Prop :=
  ∃ x y : Nat, ILR.Walk G (ILR.single u) x y v

def cyclic (G : ILR.Graph n) (u : Fin n) : Prop :=
  ∃ x y : Nat, 0 < x+y ∧ ILR.Walk G (ILR.single u) x y u

def RankOneScc (G : ILR.Graph n) (u : Fin n) : Prop :=
  cyclic G u ∧ ∀ v, Reach G u v → Reach G v u →
      ∀ x y a b : Nat, ILR.Walk G (ILR.single v) x y v →
        ILR.Walk G (ILR.single v) a b v → x*b=a*y

theorem rank_one_only_clock (E : J.PrimeData) (u : S.V)
    (h : RankOneScc S.exactGraph (S.labelsV.toFin u)) :
    u=.core .c0 ∨ u=.core .c1 := by
  obtain ⟨x,y,hpos,path⟩ := h.1
  have hp := (S.graph_walk_iff u u x y).1 path
  have hc := S.no_other_cycles hp hpos
  cases u <;> try contradiction
  case core w =>
    cases w <;> try contradiction
    · exact Or.inl rfl
    · exact Or.inr rfl
    case flower i v =>
      let hub : S.V := .core (.flower i .hub)
      obtain ⟨a,b,go⟩ := S.flower_strong_reach i v .hub
      obtain ⟨c,d,back⟩ := S.flower_strong_reach i .hub v
      obtain ⟨one,two,diff⟩ := S.flower_rank_two_witness E i
      have he := h.2 (S.labelsV.toFin hub)
        ⟨a,b,(S.graph_walk_iff _ _ _ _).2 go⟩ ⟨c,d,(S.graph_walk_iff _ _ _ _).2 back⟩
        (J.a i) 1 (J.r i) (J.b i) ((S.graph_walk_iff _ _ _ _).2 one) ((S.graph_walk_iff _ _ _ _).2 two)
      exact False.elim (diff (by simpa using he))

theorem at_most_one_rank_one_scc (E : J.PrimeData) (u v : Fin S.stateSize)
    (hu : RankOneScc S.exactGraph u) (hv : RankOneScc S.exactGraph v) :
    Reach S.exactGraph u v ∧ Reach S.exactGraph v u := by
  rw [← S.labelsV.to_from u] at hu ⊢
  rw [← S.labelsV.to_from v] at hv ⊢
  obtain hu1 | hu2 := S.rank_one_only_clock E (S.labelsV.ofFin u) hu
  · rw [hu1]
    obtain hv1 | hv2 := S.rank_one_only_clock E (S.labelsV.ofFin v) hv
    · rw [hv1]
      exact ⟨⟨0,0,(S.graph_walk_iff _ _ _ _).2 .nil⟩,⟨0,0,(S.graph_walk_iff _ _ _ _).2 .nil⟩⟩
    · rw [hv2]
      exact ⟨⟨1,0,(S.graph_walk_iff _ _ _ _).2 (Path.red Path.nil (.stay .clock))⟩,
        ⟨0,1,(S.graph_walk_iff _ _ _ _).2 (Path.blue Path.nil (.stay .lap))⟩⟩
  · rw [hu2]
    obtain hv1 | hv2 := S.rank_one_only_clock E (S.labelsV.ofFin v) hv
    · rw [hv1]
      exact ⟨⟨0,1,(S.graph_walk_iff _ _ _ _).2 (Path.blue Path.nil (.stay .lap))⟩,
        ⟨1,0,(S.graph_walk_iff _ _ _ _).2 (Path.red Path.nil (.stay .clock))⟩⟩
    · rw [hv2]
      exact ⟨⟨0,0,(S.graph_walk_iff _ _ _ _).2 .nil⟩,⟨0,0,(S.graph_walk_iff _ _ _ _).2 .nil⟩⟩

end ILR.G2Pinned.Design.Routing

#print axioms ILR.G2Pinned.Design.Routing.packed_upper
#print axioms ILR.G2Pinned.Design.Routing.packed_attained
#print axioms ILR.G2Pinned.Design.Routing.feedback_lower
#print axioms ILR.G2Pinned.Design.Routing.fvs_attained
#print axioms ILR.G2Pinned.Design.Routing.at_most_one_rank_one_scc

