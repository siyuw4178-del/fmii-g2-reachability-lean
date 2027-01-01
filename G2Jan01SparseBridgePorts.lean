import G2Jan01SparseBridgeRestraints

namespace ILR.G2Jan01.Sparse

def thetaPort2 (S : ThetaSpec) : Fin S.component.size :=
  ⟨2,by
    have a := S.shape.a2
    have b := S.shape.b4
    have r := S.shape.r2
    change 2<thetaN S.a S.b S.r
    unfold thetaN
    omega⟩

theorem theta_port_blue_in (S : ThetaSpec) (v : Fin S.component.size) :
    S.component.graph.blue v (thetaPort2 S)=false := by
  by_contra h
  have h' : S.component.graph.blue v (thetaPort2 S)=true := by cases he:S.component.graph.blue v (thetaPort2 S) <;> simp_all
  have hh := (literal_exact_blue S.a S.b S.r v (thetaPort2 S)).mp h'
  have a := S.shape.a2
  have b := S.shape.b4
  unfold blueArc at hh
  change _ at hh
  simp [thetaPort2] at hh
  omega

theorem theta_port_blue_out (S : ThetaSpec) (v : Fin S.component.size) :
    S.component.graph.blue (thetaPort2 S) v=false := by
  by_contra h
  have h' : S.component.graph.blue (thetaPort2 S) v=true := by cases he:S.component.graph.blue (thetaPort2 S) v <;> simp_all
  have hh := (literal_exact_blue S.a S.b S.r (thetaPort2 S) v).mp h'
  have a := S.shape.a2
  have r := S.shape.r2
  have ra := S.shape.ra
  unfold blueArc at hh
  simp [thetaPort2] at hh
  omega

def thetaPort : (As : List ThetaSpec) → Fin As.length → Fin (appendComponents (As.map ThetaSpec.component)).size
  | [], i => Fin.elim0 i
  | S::As, i =>
    Fin.cases ((thetaPort2 S).castAdd (appendComponents (As.map ThetaSpec.component)).size)
      (fun j => (thetaPort As j).natAdd S.component.size) i

theorem thetaPort_injective (As : List ThetaSpec) : Function.Injective (thetaPort As) := by
  induction As with
  | nil => intro a; exact Fin.elim0 a
  | cons S As ih =>
    intro i j eq
    rcases Fin.eq_zero_or_eq_succ i with hi|⟨i,hi⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with hj|⟨j,hj⟩
    · rw [hi,hj]
    · subst i
      rw [hj] at eq
      simp [thetaPort] at eq
      have he := congrArg Fin.val eq
      simp at he
      have := (thetaPort2 S).isLt
      omega
    · subst j
      rw [hi] at eq
      simp [thetaPort] at eq
      have he := congrArg Fin.val eq
      simp at he
      have := (thetaPort2 S).isLt
      omega
    · rw [hi,hj] at eq ⊢
      simp [thetaPort] at eq
      apply congrArg Fin.succ (ih _)
      apply Fin.ext
      have h := congrArg Fin.val eq
      simp at h
      omega

theorem thetaPort_blue_safe (As : List ThetaSpec) (i : Fin As.length)
    (v : Fin (appendComponents (As.map ThetaSpec.component)).size) :
    (appendComponents (As.map ThetaSpec.component)).graph.blue v (thetaPort As i)=false ∧
    (appendComponents (As.map ThetaSpec.component)).graph.blue (thetaPort As i) v=false := by
  induction As with
  | nil => exact Fin.elim0 i
  | cons S As ih =>
    rcases Fin.eq_zero_or_eq_succ i with hi|⟨i',hi⟩
    · subst i
      simp only [thetaPort,Fin.cases_zero]
      change Fin (S.component.size+(appendComponents (As.map ThetaSpec.component)).size) at v
      rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
      · simpa [appendComponents,joinComponents,joinGraph] using
          And.intro (theta_port_blue_in S v) (theta_port_blue_out S v)
      · simp [appendComponents,joinComponents,joinGraph]
    · rw [hi]
      simp only [thetaPort,Fin.cases_succ]
      change Fin (S.component.size+(appendComponents (As.map ThetaSpec.component)).size) at v
      rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
      · simp [appendComponents,joinComponents,joinGraph]
      · simpa [appendComponents,joinComponents,joinGraph] using ih i' v

def maskPort (T : Nat) (pos : 0<T) : Fin (2*T) := ⟨0,by omega⟩

theorem mask_port_blue_safe (T : Nat) (pos : 0<T) (v : Fin (2*T)) :
    (maskGraph T).blue v (maskPort T pos)=false ∧
    (maskGraph T).blue (maskPort T pos) v=false := by
  simp [maskGraph,maskPort]

def nonclockPort (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    Fin (As.length+1) → Fin (nonclock As T 0).size :=
  Fin.cases ((maskPort T pos).castAdd ((appendComponents (As.map ThetaSpec.component)).size+0))
    (fun i => ((thetaPort As i).castAdd 0).natAdd (2*T))

def actualBridgeData (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    BridgeData (3+(nonclock As T 0).size) (As.length+1) pad :=
  ⟨(1:Fin 3).castAdd _,fun i => (nonclockPort As T pos i).natAdd 3⟩

theorem nonclockPort_injective (As : List ThetaSpec) (T : Nat) (pos : 0<T) :
    Function.Injective (nonclockPort As T pos) := by
  intro i j eq
  rcases Fin.eq_zero_or_eq_succ i with hi|⟨i',hi⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with hj|⟨j',hj⟩
  · rw [hi,hj]
  · rw [hi,hj] at eq
    have he := congrArg Fin.val eq
    simp [nonclockPort,maskPort] at he
    omega
  · rw [hi,hj] at eq
    have he := congrArg Fin.val eq
    simp [nonclockPort,maskPort] at he
    omega
  · rw [hi,hj] at eq ⊢
    apply congrArg Fin.succ
    apply thetaPort_injective As
    apply Fin.ext
    have he := congrArg Fin.val eq
    simp [nonclockPort] at he
    omega

theorem nonclock_port_blue_safe (As : List ThetaSpec) (T : Nat) (pos : 0<T)
    (i : Fin (As.length+1)) (v : Fin (nonclock As T 0).size) :
    (nonclock As T 0).graph.blue v (nonclockPort As T pos i)=false ∧
    (nonclock As T 0).graph.blue (nonclockPort As T pos i) v=false := by
  rcases Fin.eq_zero_or_eq_succ i with h|⟨j,h⟩
  · rw [h]
    change Fin (2*T+((appendComponents (As.map ThetaSpec.component)).size+0)) at v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩
    · simpa only [nonclock,nonclockPort,finiteMask,paidPad,joinComponents,joinGraph,Fin.cases_zero,Fin.cases_succ,joinEdge,Fin.addCases_left,Fin.addCases_right] using mask_port_blue_safe T pos z
    · simp only [nonclock,nonclockPort,finiteMask,paidPad,joinComponents,joinGraph,Fin.cases_zero,Fin.cases_succ,joinEdge,Fin.addCases_left,Fin.addCases_right, and_self]
  · rw [h]
    change Fin (2*T+((appendComponents (As.map ThetaSpec.component)).size+0)) at v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩
    · simp only [nonclock,nonclockPort,finiteMask,paidPad,joinComponents,joinGraph,Fin.cases_zero,Fin.cases_succ,joinEdge,Fin.addCases_left,Fin.addCases_right, and_self]
    · rcases fin_join_cases z with ⟨z,rfl⟩|⟨z,rfl⟩
      · simpa only [nonclock,nonclockPort,finiteMask,paidPad,joinComponents,joinGraph,Fin.cases_zero,Fin.cases_succ,joinEdge,Fin.addCases_left,Fin.addCases_right] using thetaPort_blue_safe As j z
      · exact Fin.elim0 z

theorem actual_bridge_safe (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    BridgeSafe (sparseGraph As T 0) (actualBridgeData As T pad pos) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j e
    apply nonclockPort_injective As T pos
    apply Fin.ext
    have eq := congrArg Fin.val e
    simp [actualBridgeData] at eq
    omega
  · intro i v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩
    · simp [actualBridgeData,sparseGraph,joinGraph]
    · simpa [actualBridgeData,sparseGraph,joinGraph] using (nonclock_port_blue_safe As T pos i z).1
  · intro i v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩
    · simp [actualBridgeData,sparseGraph,joinGraph]
    · simpa [actualBridgeData,sparseGraph,joinGraph] using (nonclock_port_blue_safe As T pos i z).2
  · intro v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩ <;> simp [actualBridgeData,sparseGraph,joinGraph,clockGraph]
  · intro v
    rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩ <;> simp [actualBridgeData,sparseGraph,joinGraph,clockGraph]
  · intro i e
    have h := congrArg Fin.val e
    simp [actualBridgeData] at h
    omega

noncomputable def connectedGraph (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :=
  bridgeGraph (sparseGraph As T 0) (actualBridgeData As T pad pos)

theorem connected_graph_restrained (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    Restrained (connectedGraph As T pad pos) :=
  bridge_restrained _ _ (sparse_graph_restrained As T 0) (actual_bridge_safe As T pad pos)

theorem connected_exact_size (As : List ThetaSpec) (T pad : Nat) :
    (3+(nonclock As T 0).size)+extraN (As.length+1) pad =
      3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum+(As.length+3)+pad := by
  rw [sparse_exact_size]
  simp [extraN]
  omega

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.actual_bridge_safe
#print axioms ILR.G2Jan01.Sparse.connected_graph_restrained
#print axioms ILR.G2Jan01.Sparse.connected_exact_size

