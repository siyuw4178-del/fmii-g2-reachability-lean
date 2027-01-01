import G2Jan01SparseFiniteBracket

/-! The full physical disconnected, padded graph has the advertised
simultaneous in/out color restriction and total state-arc degree ≤3.
Virtual input arcs are deliberately excluded, as in the paper. -/
namespace ILR.G2Jan01.Sparse

def OutUnique (R : Fin n→Fin n→Bool) : Prop :=
  ∀ u v w, R u v=true → R u w=true → v=w
def InUnique (R : Fin n→Fin n→Bool) : Prop :=
  ∀ v u w, R u v=true → R w v=true → u=w
def NoFour (G : Graph n) : Prop :=
  ∀ v iR iB oR oB, G.red iR v=true → G.blue iB v=true →
       G.red v oR=true → G.blue v oB=true → False

def Restrained (G : Graph n) : Prop :=
  OutUnique G.red ∧ InUnique G.red ∧ OutUnique G.blue ∧ InUnique G.blue ∧ NoFour G

theorem theta_restrained (S : ThetaSpec) : Restrained S.component.graph := by
  change Restrained (literalTheta S.a S.b S.r)
  exact ⟨fun _ _ _ => red_out_unique _ _ _, fun _ _ _ => red_in_unique _ _ _,
    fun _ _ _ => blue_out_unique S.shape,fun _ _ _ => blue_in_unique _ _ _,
    no_four_arc_kinds S.shape⟩

theorem join_out_unique (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool)
    (hr : OutUnique R) (hs : OutUnique S) : OutUnique (joinEdge R S) := by
  intro u v w e f
  rcases fin_join_cases u with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases fin_join_cases v with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases fin_join_cases w with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;> simp at e f
  · rw [hr a b c e f]
  · rw [hs a b c e f]

theorem join_in_unique (R : Fin n→Fin n→Bool) (S : Fin m→Fin m→Bool)
    (hr : InUnique R) (hs : InUnique S) : InUnique (joinEdge R S) := by
  intro v u w e f
  rcases fin_join_cases v with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases fin_join_cases u with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    rcases fin_join_cases w with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;> simp at e f
  · rw [hr a b c e f]
  · rw [hs a b c e f]

theorem join_no_four (G : Graph n) (H : Graph m)
    (hg : NoFour G) (hh : NoFour H) : NoFour (joinGraph G H) := by
  intro v iR iB oR oB er eb fr fb
  rcases fin_join_cases v with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases fin_join_cases iR with ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
    simp [joinGraph] at er <;>
    rcases fin_join_cases iB with ⟨c,rfl⟩ | ⟨c,rfl⟩ <;>
    simp [joinGraph] at eb <;>
    rcases fin_join_cases oR with ⟨d,rfl⟩ | ⟨d,rfl⟩ <;>
    simp [joinGraph] at fr <;>
    rcases fin_join_cases oB with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;>
    simp [joinGraph] at fb
  · exact hg a b c d e er eb fr fb
  · exact hh a b c d e er eb fr fb

theorem joined_restrained (G : Graph n) (H : Graph m)
    (hg : Restrained G) (hh : Restrained H) : Restrained (joinGraph G H) := by
  obtain ⟨rO,rI,bO,bI,allG⟩ := hg
  obtain ⟨RO,RI,BO,BI,allH⟩ := hh
  exact ⟨join_out_unique _ _ rO RO,join_in_unique _ _ rI RI,
    join_out_unique _ _ bO BO,join_in_unique _ _ bI BI,join_no_four G H allG allH⟩

theorem mask_restrained (T : Nat) : Restrained (maskGraph T) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w e f
    apply Fin.ext
    simp [maskGraph] at e f
    omega
  · intro v u w e f
    apply Fin.ext
    simp [maskGraph] at e f
    omega
  · intro u v w e f
    apply Fin.ext
    simp [maskGraph] at e f
    omega
  · intro v u w e f
    apply Fin.ext
    simp [maskGraph] at e f
    omega
  · intro v iR iB oR oB hr hb fr fb
    simp [maskGraph] at fr fb
    omega

theorem clock_restrained : Restrained clockGraph := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w e f; apply Fin.ext; simp [clockGraph] at e f; omega
  · intro v u w e f; apply Fin.ext; simp [clockGraph] at e f; omega
  · intro u v w e f; apply Fin.ext; simp [clockGraph] at e f; omega
  · intro v u w e f; apply Fin.ext; simp [clockGraph] at e f; omega
  · intro v iR iB oR oB hr hb fr fb; simp [clockGraph] at hr hb fr fb; omega

theorem padding_restrained (n : Nat) : Restrained (paidPad n).graph := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · intro _ _ _ h; contradiction
  · intro _ _ _ _ _ h; contradiction

theorem empty_restrained : Restrained zeroComponent.graph := by
  exact padding_restrained 0

theorem appended_restrained (As : List Component)
    (all : ∀ A∈As, Restrained A.graph) : Restrained (appendComponents As).graph := by
  induction As with
  | nil => exact empty_restrained
  | cons A As ih =>
    exact joined_restrained _ _ (all A (by simp))
      (ih (fun B h => all B (List.mem_cons_of_mem _ h)))

theorem sparse_graph_restrained (As : List ThetaSpec) (T pad : Nat) :
    Restrained (sparseGraph As T pad) := by
  apply joined_restrained _ _ clock_restrained
  apply joined_restrained _ _ (mask_restrained T)
  apply joined_restrained _ _ _ (padding_restrained pad)
  apply appended_restrained
  intro A h
  obtain ⟨S,_,rfl⟩ := List.mem_map.mp h
  exact theta_restrained S

theorem sparse_same_n_restrained_bracket (As : List ThetaSpec) (T n : Nat)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T)
    (fit : 3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum≤n) :
    ∃ (m : Nat) (G : Graph n) (U : Inputs n m),
      Restrained G ∧ IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) := by
  let pad := n-(3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum)
  have exact_n : 3+(nonclock As T pad).size=n := by
    rw [sparse_exact_size]
    dsimp [pad]
    omega
  have ex : ∃ (m : Nat) (G : Graph (3+(nonclock As T pad).size))
      (U : Inputs (3+(nonclock As T pad).size) m),
      Restrained G ∧ IsReachableIn G U (2*(T+thetaPeriod As)+2) ∧
      (∀ N, IsReachableIn G U N → 2*thetaPeriod As≤N) :=
    ⟨_,sparseGraph As T pad,sparseInputs As T pad,
      sparse_graph_restrained As T pad,sparse_all_states_upper As T pad cop inv budget,
      fun N => sparse_target_lower As T pad N cop inv budget⟩
  rwa [exact_n] at ex

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.sparse_graph_restrained
#print axioms ILR.G2Jan01.Sparse.sparse_same_n_restrained_bracket
