import G2Jan01SparseBridgeConnected

namespace ILR.G2Jan01.Sparse

/-- The literal weakly connected construction realizes the same finite
bracket on the exact prescribed physical state budget; the extra spine,
sink and any padding are all counted. -/
theorem connected_same_n_bracket (As : List ThetaSpec) (T n : Nat) (pos : 0<T)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T)
    (fit : 3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum+(As.length+3)≤n) :
    ∃ (m : Nat) (G : Graph n) (U : Inputs n m),
      Restrained G ∧ WeaklyConnected G ∧
      IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) := by
  let pad := n-(3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum+(As.length+3))
  have exact_n : oldN As T+addedN As pad=n := by
    rw [show oldN As T+addedN As pad=3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum+(As.length+3)+pad from connected_exact_size As T pad]
    dsimp [pad]
    omega
  have h : ∃ (m : Nat) (G : Graph (oldN As T+addedN As pad))
    (U : Inputs (oldN As T+addedN As pad) m),
      Restrained G ∧ WeaklyConnected G ∧
      IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) :=
    ⟨_,connectedGraph As T pad pos,connectedInputs As T pad,connected_graph_restrained As T pad pos,
      connected_weakly_connected As T pad pos,connected_all_states_upper As T pad pos cop inv budget,
      fun N h => connected_target_lower As T pad N pos cop inv budget h⟩
  rwa [exact_n] at h

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.connected_same_n_bracket

