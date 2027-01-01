import G2Jan01StrictBridgeProps

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton

theorem d4_no_in (c : Bool) (u : Fin 4) : edge diamond4 c u 0=false := by
  cases c <;> fin_cases u <;> decide

theorem d5_no_in (c : Bool) (u : Fin 5) : edge diamond5 c u 0=false := by
  cases c <;> fin_cases u <;> decide

theorem d4_restrained : Restrained diamond4 := by
  unfold Restrained OutUnique InUnique NoFour
  decide

theorem d5_restrained : Restrained diamond5 := by
  unfold Restrained OutUnique InUnique NoFour
  decide

def d4Fan : FanPath diamond4 where
  key := Fin.val
  inj := Fin.val_injective
  bound := Fin.isLt
  edge := by
    intro u v h
    fin_cases u <;> fin_cases v <;> unfold UndirEdge at h <;> revert h <;> decide

def d5Fan : FanPath diamond5 where
  key := Fin.val
  inj := Fin.val_injective
  bound := Fin.isLt
  edge := by
    intro u v h
    fin_cases u <;> fin_cases v <;> unfold UndirEdge at h <;> revert h <;> decide

theorem red_d4_path (v : Fin 4) : ∃ p,Trace diamond4 0 p v := by
  fin_cases v
  · exact ⟨[],.nil _⟩
  · exact ⟨[(true,1)],.cons (by decide) (.nil _)⟩
  · exact ⟨[(true,1),(false,2)],.cons (by decide) (.cons (by decide) (.nil _))⟩
  · exact ⟨_,.cons (by decide : edge diamond4 false 0 3=true) (.nil _)⟩

theorem red_d5_path (v : Fin 5) : ∃ p,Trace diamond5 0 p v := by
  fin_cases v
  · exact ⟨[],.nil _⟩
  · exact ⟨[(true,1)],.cons (by decide) (.nil _)⟩
  · exact ⟨[(true,1),(false,2)],.cons (by decide) (.cons (by decide) (.nil _))⟩
  · exact ⟨[(true,1),(false,2),(true,3)],.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _)))⟩
  · exact ⟨_,.cons (by decide : edge diamond5 false 0 4=true) (.nil _)⟩

theorem rail_root_no_in (k : Nat) (c : Bool) (u : Fin (railN k)) :
    edge (diamondRail k) c u (railRoot k)=false := by
  cases k with
  | zero=>exact d5_no_in c u
  | succ k=>
    rw [rail_root_succ]
    change edge (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false)
      c u ((0:Fin 4).castAdd (railN k))=false
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · rw [bridge_edge_LL]
      exact d4_no_in c u
    · simp

theorem rail_sink_no_out (k : Nat) (c : Bool) (u : Fin (railN k)) :
    edge (diamondRail k) c (railSink k) u=false := by
  induction k with
  | zero=>exact d5_sink_no c u
  | succ k ih=>
    rw [rail_sink_succ]
    change edge (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false)
      c ((railSink k).natAdd 4) u=false
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩
    · simp
    · rw [bridge_edge_RR]
      exact ih u

theorem rail_restrained (k : Nat) : Restrained (diamondRail k) := by
  induction k with
  | zero=>exact d5_restrained
  | succ k ih=>
    exact terminal_bridge_restrained (G:=diamond4) (H:=diamondRail k) (a:=3)
      (b:=railRoot k) (red:=false) d4_restrained ih d4_sink_no (rail_root_no_in k)

theorem rail_polygon (k : Nat) : OuterPolygonCertified (diamondRail k) := by
  induction k with
  | zero=>exact ⟨fan_polygon d5Fan⟩
  | succ k ih=>exact bridge_outer_polygon ⟨fan_polygon d4Fan⟩ ih 3 (railRoot k) false

theorem rail_width (k : Nat) : WidthTwoCertified (diamondRail k) := by
  have d4 : WidthTwoCertified diamond4 :=
    ⟨fanCertificate d4Fan (by decide),fan_vertex_cover d4Fan,fan_edge_cover d4Fan⟩
  induction k with
  | zero=>exact ⟨fanCertificate d5Fan (by decide),fan_vertex_cover d5Fan,fan_edge_cover d5Fan⟩
  | succ k ih=>exact bridge_width_two (a:=3) (b:=railRoot k) (red:=false) d4 ih

theorem rail_all_directed (k : Nat) (v : Fin (railN k)) :
    ∃ p,Trace (diamondRail k) (railRoot k) p v := by
  induction k with
  | zero=>exact red_d5_path v
  | succ k ih=>
    rw [rail_root_succ]
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · obtain ⟨p,t⟩ := red_d4_path v
      exact ⟨_,lift_trace_left (H:=diamondRail k) (a:=3) (b:=railRoot k) (red:=false) t⟩
    · obtain ⟨p,tp⟩ := red_d4_path 3
      obtain ⟨q,tq⟩ := ih v
      exact ⟨_,bridge_trace_assemble (G:=diamond4) (H:=diamondRail k) (a:=3)
        (b:=railRoot k) (red:=false) tp tq⟩

theorem rail_weak (k : Nat) : WeaklyConnected (diamondRail k) := by
  intro u v
  obtain ⟨p,hp⟩ := rail_all_directed k u
  obtain ⟨q,hq⟩ := rail_all_directed k v
  exact .trans (weak_symm (trace_weak hp)) (trace_weak hq)

theorem d4_edge_advance (c : Bool) (u v : Fin 4) (e : edge diamond4 c u v=true) :
    u.val<v.val := by
  cases c <;> fin_cases u <;> fin_cases v <;> revert e <;> decide

theorem d5_edge_advance (c : Bool) (u v : Fin 5) (e : edge diamond5 c u v=true) :
    u.val<v.val := by
  cases c <;> fin_cases u <;> fin_cases v <;> revert e <;> decide

theorem rail_edge_advance (k : Nat) (c : Bool) (u v : Fin (railN k))
    (e : edge (diamondRail k) c u v=true) : u.val<v.val := by
  induction k with
  | zero=>exact d5_edge_advance c u v e
  | succ k ih=>
    change edge (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false) c u v=true at e
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · simp only [bridge_edge_LL] at e
      exact d4_edge_advance c u v e
    · have hu := u.isLt
      simp
      omega
    · simp at e
    · simp only [bridge_edge_RR] at e
      have h := ih u v e
      simp
      omega

theorem rail_trace_advance (k : Nat) {u v : Fin (railN k)} {p : List (Step (railN k))}
    (tr : Trace (diamondRail k) u p v) : u.val+p.length≤v.val := by
  induction tr with
  | nil=>simp
  | cons e t ih=>
    have h := rail_edge_advance k _ _ _ e
    simp only [List.length_cons]
    omega

theorem rail_acyclic (k : Nat) (C : Circle (diamondRail k)) : False := by
  have e := rail_trace_advance k C.simple.2.1
  have pos := C.simple.1
  omega

theorem rail_classA (k : Nat) : ClassA (diamondRail k) := by
  intro u v p tr ne rk1 rk2 ht C D hc hd
  exact False.elim (rail_acyclic k C)

/-- Actual rail graph satisfies the exact intersection graph conditions,
except no claim is made here about the entire attached system's input
isolation. Both topology certificates are separate. -/
theorem rail_strict_graph (k : Nat) : StrictGraphCertified (diamondRail k) := by
  have h := (restrained_iff_numeric _).1 (rail_restrained k)
  exact ⟨⟨rail_classA k,rail_weak k,h.1,h.2⟩,rail_polygon k,rail_width k⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.rail_restrained
#print axioms ILR.G2Jan01.Strict.rail_polygon
#print axioms ILR.G2Jan01.Strict.rail_width
#print axioms ILR.G2Jan01.Strict.rail_all_directed
#print axioms ILR.G2Jan01.Strict.rail_acyclic
#print axioms ILR.G2Jan01.Strict.rail_strict_graph

