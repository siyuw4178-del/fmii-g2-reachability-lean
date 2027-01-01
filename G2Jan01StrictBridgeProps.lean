import G2Jan01StrictDiamondRail

namespace ILR.G2Jan01.Strict
open Sparse
variable {n m : Nat} {G : Graph n} {H : Graph m}
variable {a : Fin n} {b : Fin m} {red : Bool}

def EdgeOutUnique (G : Graph n) (c : Bool) : Prop :=
  ∀ u v w,edge G c u v=true → edge G c u w=true → v=w
def EdgeInUnique (G : Graph n) (c : Bool) : Prop :=
  ∀ v u w,edge G c u v=true → edge G c w v=true → u=w

theorem bridge_out_unique (c : Bool) (g : EdgeOutUnique G c) (h : EdgeOutUnique H c)
    (noOut : ∀ d w,edge G d a w=false) : EdgeOutUnique (oneBridgeGraph G H a b red) c := by
  intro u v w e f
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
  rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp only [bridge_edge_LL] at e f
    exact congrArg (Fin.castAdd m) (g _ _ _ e f)
  · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR c u w).1 f
    rw [bridge_edge_LL,noOut] at e
    contradiction
  · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR c u v).1 e
    rw [bridge_edge_LL,noOut] at f
    contradiction
  · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c u v).1 e
    obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c u w).1 f
    rfl
  · simp at e
  · simp at e
  · simp at f
  · simp only [bridge_edge_RR] at e f
    exact congrArg (Fin.natAdd n) (h _ _ _ e f)

theorem bridge_in_unique (c : Bool) (g : EdgeInUnique G c) (h : EdgeInUnique H c)
    (noIn : ∀ d w,edge H d w b=false) : EdgeInUnique (oneBridgeGraph G H a b red) c := by
  intro v u w e f
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp only [bridge_edge_LL] at e f
    exact congrArg (Fin.castAdd m) (g _ _ _ e f)
  · simp at f
  · simp at e
  · simp at e
  · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR c u v).1 e
    obtain ⟨rfl,_,_⟩ := (bridge_edge_LR c w v).1 f
    rfl
  · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c u v).1 e
    rw [bridge_edge_RR,noIn] at f
    contradiction
  · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c w v).1 f
    rw [bridge_edge_RR,noIn] at e
    contradiction
  · simp only [bridge_edge_RR] at e f
    exact congrArg (Fin.natAdd n) (h _ _ _ e f)

theorem bridge_no_four (hg : NoFour G) (hh : NoFour H)
    (noOut : ∀ d w,edge G d a w=false) (noIn : ∀ d w,edge H d w b=false) :
    NoFour (oneBridgeGraph G H a b red) := by
  intro v iR iB oR oB ir ib or ob
  change edge (oneBridgeGraph G H a b red) true iR v=true at ir
  change edge (oneBridgeGraph G H a b red) false iB v=true at ib
  change edge (oneBridgeGraph G H a b red) true v oR=true at or
  change edge (oneBridgeGraph G H a b red) false v oB=true at ob
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rcases fin_join_cases iR with ⟨iR,rfl⟩|⟨iR,rfl⟩
    · rcases fin_join_cases iB with ⟨iB,rfl⟩|⟨iB,rfl⟩
      · rcases fin_join_cases oR with ⟨oR,rfl⟩|⟨oR,rfl⟩ <;>
        rcases fin_join_cases oB with ⟨oB,rfl⟩|⟨oB,rfl⟩
        · simp only [bridge_edge_LL] at ir ib or ob
          exact hg _ _ _ _ _ ir ib or ob
        · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR false v oB).1 ob
          rw [bridge_edge_LL,noOut] at or
          contradiction
        · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR true v oR).1 or
          rw [bridge_edge_LL,noOut] at ob
          contradiction
        · have a := ((bridge_edge_LR true v oR).1 or).2.2
          have b := ((bridge_edge_LR false v oB).1 ob).2.2
          rw [←a] at b
          contradiction
      · simp at ib
    · simp at ir
  · rcases fin_join_cases oR with ⟨oR,rfl⟩|⟨oR,rfl⟩
    · simp at or
    · rcases fin_join_cases oB with ⟨oB,rfl⟩|⟨oB,rfl⟩
      · simp at ob
      · rcases fin_join_cases iR with ⟨iR,rfl⟩|⟨iR,rfl⟩ <;>
        rcases fin_join_cases iB with ⟨iB,rfl⟩|⟨iB,rfl⟩
        · have a := ((bridge_edge_LR true iR v).1 ir).2.2
          have b := ((bridge_edge_LR false iB v).1 ib).2.2
          rw [←a] at b
          contradiction
        · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR true iR v).1 ir
          rw [bridge_edge_RR,noIn] at ib
          contradiction
        · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR false iB v).1 ib
          rw [bridge_edge_RR,noIn] at ir
          contradiction
        · simp only [bridge_edge_RR] at ir ib or ob
          exact hh _ _ _ _ _ ir ib or ob

/-- True state degree <=3 and both color in/out uniqueness survive the
one-way bridge from a sink to a source; no extra hidden arcs. -/
theorem terminal_bridge_restrained (g : Restrained G) (h : Restrained H)
    (noOut : ∀ d w,edge G d a w=false) (noIn : ∀ d w,edge H d w b=false) :
    Restrained (oneBridgeGraph G H a b red) := by
  obtain ⟨grO,grI,gbO,gbI,gN⟩ := g
  obtain ⟨hrO,hrI,hbO,hbI,hN⟩ := h
  exact ⟨bridge_out_unique true grO hrO noOut,bridge_in_unique true grI hrI noIn,
    bridge_out_unique false gbO hbO noOut,bridge_in_unique false gbI hbI noIn,
    bridge_no_four gN hN noOut noIn⟩

theorem bridge_width_two (g : WidthTwoCertified G) (h : WidthTwoCertified H) :
    WidthTwoCertified (oneBridgeGraph G H a b red) := by
  obtain ⟨L,allL,edgesL⟩ := g
  obtain ⟨R,allR,edgesR⟩ := h
  let L' := L.map (leftEmb n m)
  let R' := R.map (rightEmb n m)
  obtain ⟨i,hi⟩ := allL a
  obtain ⟨j,hj⟩ := allR b
  have ha : a.castAdd m∈L'.bags i := Finset.mem_map.mpr ⟨a,hi,rfl⟩
  have hb : b.natAdd n∈R'.bags j := Finset.mem_map.mpr ⟨b,hj,rfl⟩
  have disj : ∀ z,L'.has z→¬R'.has z := by
    intro z hL hR
    obtain ⟨x,_,e⟩ := (map_has_exact L (leftEmb n m) z).1 hL
    obtain ⟨y,_,f⟩ := (map_has_exact R (rightEmb n m) z).1 hR
    exact left_right_ne x y (e.trans f.symm)
  obtain ⟨C,allC,oldE,newE⟩ := attach_bridge_certificate L' R'
    (a.castAdd m) (b.natAdd n) i j ha hb disj
  refine ⟨C,?_,?_⟩
  · intro v
    apply (allC v).2
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · exact Or.inl ((map_has_exact L (leftEmb n m) _).2 ⟨v,allL v,rfl⟩)
    · exact Or.inr ((map_has_exact R (rightEmb n m) _).2 ⟨v,allR v,rfl⟩)
  · intro u v he
    rcases oneBridge_edge_cases G H a b red u v he with
      ⟨x,y,rfl,rfl,e⟩|⟨x,y,rfl,rfl,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact oldE _ _ (Or.inl (map_edge L (leftEmb n m) x y (edgesL x y e)))
    · exact oldE _ _ (Or.inr (map_edge R (rightEmb n m) x y (edgesR x y e)))
    · exact newE
    · obtain ⟨i,hu,hv⟩ := newE
      exact ⟨i,hv,hu⟩

theorem bridge_weak_left {u v : Fin n} (h : WeakReach G u v) :
    WeakReach (oneBridgeGraph G H a b red) (u.castAdd m) (v.castAdd m) := by
  induction h with
  | refl=>exact .refl _
  | edge h=>apply WeakReach.edge
            simpa [UndirEdge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne] using h
  | trans _ _ i j=>exact .trans i j

theorem bridge_weak_right {u v : Fin m} (h : WeakReach H u v) :
    WeakReach (oneBridgeGraph G H a b red) (u.natAdd n) (v.natAdd n) := by
  induction h with
  | refl=>exact .refl _
  | edge h=>apply WeakReach.edge
            simpa [UndirEdge,oneBridgeGraph,joinGraph,left_right_ne,right_left_ne] using h
  | trans _ _ i j=>exact .trans i j

theorem bridge_weak_connected (g : WeaklyConnected G) (h : WeaklyConnected H) :
    WeaklyConnected (oneBridgeGraph G H a b red) := by
  have bridge : WeakReach (oneBridgeGraph G H a b red) (a.castAdd m) (b.natAdd n) := by
    apply WeakReach.edge
    have e := (bridge_edge_LR (G:=G) (H:=H) red a b).2 ⟨rfl,rfl,rfl⟩
    cases red
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
  intro u v
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact bridge_weak_left (g u v)
  · exact .trans (bridge_weak_left (g u a)) (.trans bridge (bridge_weak_right (h b v)))
  · exact .trans (bridge_weak_right (h u b)) (.trans (weak_symm bridge) (bridge_weak_left (g a v)))
  · exact bridge_weak_right (h u v)

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.terminal_bridge_restrained
#print axioms ILR.G2Jan01.Strict.bridge_width_two
#print axioms ILR.G2Jan01.Strict.bridge_weak_connected

