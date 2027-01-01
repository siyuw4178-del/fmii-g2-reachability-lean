
import G2Jan01PinnedPrimeAssembly

/-! Structural SCC/rank evidence on the same graph, not a separate abstract
multigraph. -/
namespace ILR.G2Pinned
namespace Design
variable (J : Design)

def level : J.Payload → Nat
  | .c0 | .c1 => 0
  | .target => 1
  | .feed j => j.val
  | .mask j => j.val
  | .flower _ _ => J.A

def cycleCandidate : J.Payload → Prop
  | .c0 | .c1 | .flower _ _ => True
  | _ => False

theorem level_red {v w : J.Payload} (h : J.R v w) : J.level v ≤ J.level w := by
  cases h <;> simp [level] <;> omega
theorem level_blue {v w : J.Payload} (h : J.B v w) : J.level v ≤ J.level w := by
  cases h <;> simp [level]
  all_goals omega

theorem level_red_strict {v w : J.Payload} (h : J.R v w) (hn : ¬J.cycleCandidate w) :
    J.level v < J.level w := by
  cases h <;> simp [level,cycleCandidate] at hn ⊢ <;> omega
theorem level_blue_strict {v w : J.Payload} (h : J.B v w) (hn : ¬J.cycleCandidate w) :
    J.level v < J.level w := by
  cases h <;> simp [level,cycleCandidate] at hn ⊢
  all_goals omega

namespace Routing
variable {J} (S : J.Routing)
def levelV : S.V → Nat
  | .root => 0
  | .redSpine i => i.val+1
  | .blueSpine i => i.val+1
  | .core w => S.nr+S.nb+1+J.level w

def cyclicV : S.V → Prop
  | .core w => J.cycleCandidate w
  | _ => False

theorem levelV_red {v w : S.V} (h : S.layout.Red v w) : S.levelV v ≤ S.levelV w := by
  cases h with
  | begin _ => simp [levelV]
  | along e => simp [levelV]; omega
  | @exit i v _ => simp [levelV]; have := i.isLt; omega
  | stay h => exact Nat.add_le_add_left (J.level_red h) _

theorem levelV_blue {v w : S.V} (h : S.layout.Blue v w) : S.levelV v ≤ S.levelV w := by
  cases h with
  | begin _ => simp [levelV]
  | along e => simp [levelV]; omega
  | @exit i v _ => simp [levelV]; have := i.isLt; omega
  | stay h => exact Nat.add_le_add_left (J.level_blue h) _

theorem outside_incoming_red {v w : S.V} (h : S.layout.Red v w) (hn : ¬S.cyclicV w) :
    S.levelV v < S.levelV w := by
  cases h with
  | begin _ => simp [levelV]
  | along e => simp [levelV]; omega
  | @exit i v _ => simp [levelV]; have := i.isLt; omega
  | stay h => exact Nat.add_lt_add_left (J.level_red_strict h hn) _

theorem outside_incoming_blue {v w : S.V} (h : S.layout.Blue v w) (hn : ¬S.cyclicV w) :
    S.levelV v < S.levelV w := by
  cases h with
  | begin _ => simp [levelV]
  | along e => simp [levelV]; omega
  | @exit i v _ => simp [levelV]; have := i.isLt; omega
  | stay h => exact Nat.add_lt_add_left (J.level_blue_strict h hn) _

theorem level_path {v w : S.V} {x y : Nat} (h : Path S.layout.Red S.layout.Blue v x y w) :
    S.levelV v ≤ S.levelV w := by
  induction h with
  | nil => exact Nat.le_refl _
  | red _ he ih => exact ih.trans (S.levelV_red he)
  | blue _ he ih => exact ih.trans (S.levelV_blue he)

theorem end_outside_strict {v w : S.V} {x y : Nat}
    (h : Path S.layout.Red S.layout.Blue v x y w) (hp : 0 < x+y) (hn : ¬S.cyclicV w) :
    S.levelV v < S.levelV w := by
  cases h with
  | nil => omega
  | red pre he => exact lt_of_le_of_lt (S.level_path pre) (S.outside_incoming_red he hn)
  | blue pre he => exact lt_of_le_of_lt (S.level_path pre) (S.outside_incoming_blue he hn)

theorem no_other_cycles {v : S.V} {x y : Nat}
    (h : Path S.layout.Red S.layout.Blue v x y v) (hp : 0 < x+y) : S.cyclicV v := by
  by_contra hn
  exact (Nat.lt_irrefl _) (S.end_outside_strict h hp hn)

theorem core_stays_core {s : J.Payload} {w : S.V} {x y : Nat}
    (h : Path S.layout.Red S.layout.Blue (.core s) x y w) :
    ∃ t, w = .core t ∧ Path J.R J.B s x y t := by
  induction h with
  | nil => exact ⟨s,rfl,.nil⟩
  | red _ he ih =>
    obtain ⟨t,rfl,ht⟩ := ih
    cases he with | stay he => exact ⟨_,rfl,ht.red he⟩
  | blue _ he ih =>
    obtain ⟨t,rfl,ht⟩ := ih
    cases he with | stay he => exact ⟨_,rfl,ht.blue he⟩

theorem clock_closed_balanced {x y : Nat}
    (h : Path S.layout.Red S.layout.Blue (.core .c0) x y (.core .c0) ∨
      Path S.layout.Red S.layout.Blue (.core .c1) x y (.core .c1)) : x = y := by
  rcases h with h | h
  · obtain ⟨v,eq,p⟩ := S.core_stays_core h
    have hv := Vertex.core.inj eq
    subst v
    exact (J.clock_paths p).symm
  · obtain ⟨v,eq,p⟩ := S.core_stays_core h
    have hv := Vertex.core.inj eq
    subst v
    have one : Path J.R J.B .c0 1 0 .c1 := (Path.nil).red Design.R.clock
    have hh := J.clock_paths (one.join p)
    change 1+x = 0+y+1 at hh
    omega

theorem distinct_flowers_unreachable {i j : Fin J.q} {e : J.Flower i} {f : J.Flower j}
    {x y : Nat} (hn : i ≠ j) :
    ¬ Path S.layout.Red S.layout.Blue (.core (.flower i e)) x y (.core (.flower j f)) := by
  intro h
  obtain ⟨v,eq,p⟩ := S.core_stays_core h
  have hv := Vertex.core.inj eq
  subst v
  obtain ⟨hh,_⟩ := J.flower_paths p
  exact hn hh

theorem flower_strong_reach (i : Fin J.q) (u v : J.Flower i) :
    ∃ x y, Path S.layout.Red S.layout.Blue (.core (.flower i u)) x y (.core (.flower i v)) := by
  obtain ⟨x,y,_hs,p⟩ := BNode.suffix_bounded (J.ha i) (J.hr i) (J.hb i) (J.hua i) (J.hvb i) u
  obtain ⟨z,t,_hq,q⟩ := BNode.prefix_bounded (J.ha i) (J.hr i) (J.hb i) (J.hua i) (J.hvb i) v
  exact ⟨x+z,y+t,(J.bouquet_inclusion (p.join q)).map (Vertex.core : J.Payload → S.V)
    (fun _ _ he => Layout.Red.stay he) (fun _ _ he => Layout.Blue.stay he)⟩

theorem flower_rank_two_witness (E : PrimeData J) (i : Fin J.q) :
    let hub := (Vertex.core (.flower i .hub) : S.V)
    Path S.layout.Red S.layout.Blue hub (J.a i) 1 hub ∧
    Path S.layout.Red S.layout.Blue hub (J.r i) (J.b i) hub ∧
    J.a i*J.b i ≠ J.r i := by
  have one := J.bouquet_inclusion (i := i) (BNode.genuine_U_cycle (J.ha i))
  have two := J.bouquet_inclusion (i := i) (BNode.genuine_V_cycle (J.hr i) (J.hb i))
  exact ⟨one.map Vertex.core (fun _ _ he => Layout.Red.stay he) (fun _ _ he => Layout.Blue.stay he),
    two.map Vertex.core (fun _ _ he => Layout.Red.stay he) (fun _ _ he => Layout.Blue.stay he),
    by have := E.det i; have := (E.prime i).pos; omega⟩


/-- Transport arbitrary state-to-state walk (not just the distinguished
input-origin walks) to the same finite ILR.Graph. -/
theorem graph_walk_iff (u v : S.V) (x y : Nat) :
    let L := Vertex.labels (nr := S.nr) (nb := S.nb) J.exactLabels
    ILR.Walk S.exactGraph (ILR.single (L.toFin u)) x y (L.toFin v) ↔
      Path S.layout.Red S.layout.Blue u x y v := by
  intro L
  constructor
  · intro h
    have hp := path_of_walk L S.layout.Red S.layout.Blue h
    simpa only [L.from_to] using hp
  · exact walk_of_path L S.layout.Red S.layout.Blue

theorem clock_cannot_reach_flower (i : Fin J.q) (w : J.Flower i) {x y : Nat} :
    ¬ Path S.layout.Red S.layout.Blue (.core .c0) x y (.core (.flower i w)) ∧
    ¬ Path S.layout.Red S.layout.Blue (.core .c1) x y (.core (.flower i w)) := by
  constructor
  · intro p
    obtain ⟨v,eq,hp⟩ := S.core_stays_core p
    have hv := Vertex.core.inj eq
    subst v
    exact J.clock_paths hp
  · intro p
    obtain ⟨v,eq,hp⟩ := S.core_stays_core p
    have hv := Vertex.core.inj eq
    subst v
    have h0 : Path J.R J.B .c0 1 0 .c1 := Path.nil.red Design.R.clock
    exact J.clock_paths (h0.join hp)

theorem phase_proper_of_fewer_vertices {q : Nat} [NeZero q] (i : Fin J.q)
    (small : J.a i+J.r i+J.b i < q) :
    ∃ z : ZMod q, ¬ BNode.HasPhase q (J.a i) (J.r i) (J.b i) z := by
  classical
  by_contra! h
  have surj : Function.Surjective (BNode.phase q : J.Flower i → ZMod q) := h
  have hc := Fintype.card_le_of_surjective _ surj
  rw [ZMod.card,J.flower_card] at hc
  omega

end Routing
end Design
end ILR.G2Pinned

#print axioms ILR.G2Pinned.Design.Routing.no_other_cycles
#print axioms ILR.G2Pinned.Design.Routing.clock_closed_balanced
#print axioms ILR.G2Pinned.Design.Routing.distinct_flowers_unreachable
#print axioms ILR.G2Pinned.Design.Routing.flower_strong_reach
#print axioms ILR.G2Pinned.Design.Routing.flower_rank_two_witness

#print axioms ILR.G2Pinned.Design.Routing.graph_walk_iff
#print axioms ILR.G2Pinned.Design.Routing.clock_cannot_reach_flower
#print axioms ILR.G2Pinned.Design.Routing.phase_proper_of_fewer_vertices

