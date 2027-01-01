import G2Jan01StrictLongCentralWidth

namespace ILR.G2Jan01.Strict
open ILR.G2Jan01 ILR.G2Jan01.Sparse
variable {n m : Nat} {G : Graph n} {H : Graph m}
variable {a : Fin n} {b : Fin m} {red : Bool}

/-- The source may already have an opposite-color output. Only the
new bridge color must be free. -/
theorem spare_bridge_out_unique (c : Bool) (g : EdgeOutUnique G c) (h : EdgeOutUnique H c)
    (noOut : ∀ w,edge G red a w=false) : EdgeOutUnique (oneBridgeGraph G H a b red) c := by
  intro u v w e f
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
  rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · simp only [bridge_edge_LL] at e f
    exact congrArg (Fin.castAdd m) (g _ _ _ e f)
  · obtain ⟨rfl,_,ec⟩ := (bridge_edge_LR c u w).1 f
    rw [bridge_edge_LL,ec,noOut] at e
    contradiction
  · obtain ⟨rfl,_,ec⟩ := (bridge_edge_LR c u v).1 e
    rw [bridge_edge_LL,ec,noOut] at f
    contradiction
  · obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c u v).1 e
    obtain ⟨_,rfl,_⟩ := (bridge_edge_LR c u w).1 f
    rfl
  · simp at e
  · simp at e
  · simp at f
  · simp only [bridge_edge_RR] at e f
    exact congrArg (Fin.natAdd n) (h _ _ _ e f)

def NotBothIn (G : Graph n) (a : Fin n) : Prop :=
  ∀ u v, ¬ (edge G true u a=true ∧ edge G false v a=true)

theorem spare_bridge_no_four (hg : NoFour G) (hh : NoFour H)
    (notBoth : NotBothIn G a) (noIn : ∀ d w,edge H d w b=false) :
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
          simp only [bridge_edge_LL] at ir ib
          exact notBoth iR iB ⟨ir,ib⟩
        · obtain ⟨rfl,_,_⟩ := (bridge_edge_LR true v oR).1 or
          simp only [bridge_edge_LL] at ir ib
          exact notBoth iR iB ⟨ir,ib⟩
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

/-- Faithful attachment of a directed component at a free-colored
physical address/port, maintaining actual numeric total degree <=3. -/
theorem spare_bridge_restrained (g : Restrained G) (h : Restrained H)
    (noOut : ∀ w,edge G red a w=false) (notBoth : NotBothIn G a)
    (noIn : ∀ d w,edge H d w b=false) :
    Restrained (oneBridgeGraph G H a b red) := by
  obtain ⟨grO,grI,gbO,gbI,gN⟩ := g
  obtain ⟨hrO,hrI,hbO,hbI,hN⟩ := h
  exact ⟨spare_bridge_out_unique true grO hrO noOut,bridge_in_unique true grI hrI noIn,
    spare_bridge_out_unique false gbO hbO noOut,bridge_in_unique false gbI hbI noIn,
    spare_bridge_no_four gN hN notBoth noIn⟩

theorem left_spare_survives {u : Fin n} (different : u≠a) (color : Bool)
    (free : ∀ v,edge G color u v=false) :
    ∀ v,edge (oneBridgeGraph G H a b red) color (u.castAdd m) v=false := by
  intro v
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [bridge_edge_LL,free]
  · apply Bool.eq_false_iff.mpr
    intro h
    exact different ((bridge_edge_LR color u v).mp h).1

theorem left_notBoth_survives {u : Fin n} (h : NotBothIn G u) :
    NotBothIn (oneBridgeGraph G H a b red) (u.castAdd m) := by
  intro v w ⟨e,f⟩
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;> rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
  · exact h v w ⟨by simpa using e,by simpa using f⟩
  · simp at f
  · simp at e
  · simp at e

namespace LongCentral
variable {d X : Nat}
theorem address_blue_free (hd : 3≤d) (u : Fin (cost d X)) (port : 6*d+6≤u.val) :
    ∀ v,edge (graph d X) false u v=false := by
  intro v
  apply Bool.eq_false_iff.mpr
  intro h
  have e := (actual_blue u v).mp h
  unfold B at e
  rcases e with e|e|e|e|e|e|e|e <;> omega

theorem address_notBothIn (hd : 3≤d) (u : Fin (cost d X)) (port : 6*d+6≤u.val) :
    NotBothIn (graph d X) u := by
  intro v w ⟨e,f⟩
  have r := (actual_red v u).mp e
  have b := (actual_blue w u).mp f
  unfold R at r
  unfold B at b
  rcases r with r|r|r|r|r|r <;> rcases b with b|b|b|b|b|b|b|b <;> omega

theorem address_attach_restrained (hd : 3≤d) (u : Fin (cost d X)) (port : 6*d+6≤u.val)
    {H : Graph m} (b : Fin m) (hr : Restrained H) (noIn : ∀ c v,edge H c v b=false) :
    Restrained (oneBridgeGraph (graph d X) H u b false) :=
  spare_bridge_restrained (restrained hd) hr (address_blue_free hd u port)
    (address_notBothIn hd u port) noIn

end LongCentral
end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.spare_bridge_restrained
#print axioms ILR.G2Jan01.Strict.left_spare_survives
#print axioms ILR.G2Jan01.Strict.left_notBoth_survives
#print axioms ILR.G2Jan01.Strict.LongCentral.address_attach_restrained

