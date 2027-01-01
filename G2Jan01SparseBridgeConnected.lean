import G2Jan01SparseBridgeReach

namespace ILR.G2Jan01.Sparse

def UndirEdge (G : Graph n) (u v : Fin n) : Prop :=
  G.red u v=true ∨ G.blue u v=true ∨ G.red v u=true ∨ G.blue v u=true

/-- Weak reachability in the real graph forgetting direction and color. -/
inductive WeakReach (G : Graph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : WeakReach G v v
  | edge {u v : Fin n} : UndirEdge G u v → WeakReach G u v
  | trans {u v w : Fin n} : WeakReach G u v → WeakReach G v w → WeakReach G u w

theorem weak_symm {G : Graph n} {u v : Fin n} (h : WeakReach G u v) : WeakReach G v u := by
  induction h with
  | refl _ => exact .refl _
  | edge h =>
    apply WeakReach.edge
    unfold UndirEdge at *
    tauto
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

def WeaklyConnected (G : Graph n) : Prop :=
  ∀ u v, WeakReach G u v

theorem weak_join_left {G : Graph n} {H : Graph m} {u v : Fin n} (h : WeakReach G u v) :
    WeakReach (joinGraph G H) (u.castAdd m) (v.castAdd m) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (by simpa [UndirEdge,joinGraph] using h)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem weak_join_right {G : Graph n} {H : Graph m} {u v : Fin m} (h : WeakReach H u v) :
    WeakReach (joinGraph G H) (u.natAdd n) (v.natAdd n) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (by simpa [UndirEdge,joinGraph] using h)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem weak_bridge_left (D : BridgeData n k pad) {G : Graph n} {u v : Fin n} (h : WeakReach G u v) :
    WeakReach (bridgeGraph G D) (u.castAdd (extraN k pad)) (v.castAdd (extraN k pad)) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (by simpa [UndirEdge] using h)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem theta_weak_root (S : ThetaSpec) (v : Fin S.component.size) :
    WeakReach S.component.graph ⟨0,by have := (thetaPort2 S).isLt; omega⟩ v := by
  let N := S.component.size
  let z : Fin N := ⟨0,by have := (thetaPort2 S).isLt; omega⟩
  change WeakReach S.component.graph z v
  have a := S.shape.a2
  have b := S.shape.b4
  have r := S.shape.r2
  have ra := S.shape.ra
  have all : ∀ j : Nat, ∀ jN : j<N, WeakReach S.component.graph z ⟨j,jN⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro jN
      by_cases hj : j=0
      · subst j
        exact .refl _
      · by_cases small : j≤S.a
        · let x : Fin N := ⟨j-1,by omega⟩
          have p := ih (j-1) (by omega) x.isLt
          have edge : S.component.graph.red x ⟨j,jN⟩=true :=
            (literal_exact_red _ _ _ _ _).mpr (Or.inl ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩)
          exact .trans p (.edge (Or.inl edge))
        · by_cases next : j=S.a+1
          · let x : Fin N := ⟨1,by omega⟩
            have p := ih 1 (by omega) x.isLt
            have edge : S.component.graph.blue x ⟨j,jN⟩=true :=
              (literal_exact_blue _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl,next⟩))
            exact .trans p (.edge (Or.inr (Or.inl edge)))
          · let x : Fin N := ⟨j-1,by omega⟩
            have p := ih (j-1) (by omega) x.isLt
            by_cases blue : j≤S.a+S.b
            · have edge : S.component.graph.blue x ⟨j,jN⟩=true :=
                (literal_exact_blue _ _ _ _ _).mpr (Or.inr (Or.inr ⟨by dsimp [x]; omega,by dsimp [x]; omega,by dsimp [x]; omega⟩))
              exact .trans p (.edge (Or.inr (Or.inl edge)))
            · have edge : S.component.graph.red x ⟨j,jN⟩=true :=
                (literal_exact_red _ _ _ _ _).mpr (Or.inr ⟨by dsimp [x]; omega,
                  Or.inl ⟨by change j-1+1<N; omega,by dsimp [x]; omega⟩⟩)
              exact .trans p (.edge (Or.inl edge))
  exact all v.val v.isLt

theorem theta_weak_port (S : ThetaSpec) (v : Fin S.component.size) :
    WeakReach S.component.graph (thetaPort2 S) v :=
  .trans (weak_symm (theta_weak_root S (thetaPort2 S))) (theta_weak_root S v)

theorem mask_weak_port (T : Nat) (pos : 0<T) (v : Fin (2*T)) :
    WeakReach (maskGraph T) (maskPort T pos) v := by
  have all : ∀ j : Nat, ∀ jn : j<2*T, WeakReach (maskGraph T) (maskPort T pos) ⟨j,jn⟩ := by
    intro j
    induction j with
    | zero => intro _; exact .refl _
    | succ j ih =>
      intro jn
      have p := ih (by omega)
      have edge : UndirEdge (maskGraph T) (⟨j,by omega⟩) ⟨j+1,jn⟩ := by
        by_cases h : j=0 ∨ j%2=1
        · exact Or.inl (by simp [maskGraph]; omega)
        · exact Or.inr (Or.inl (by simp [maskGraph]; omega))
      exact .trans p (.edge edge)
  exact all v.val v.isLt

theorem clock_weak_exit (v : Fin 3) : WeakReach clockGraph (1:Fin 3) v := by
  have h0 : WeakReach clockGraph (1:Fin 3) (0:Fin 3) :=
    .edge (Or.inr (Or.inl (by decide)))
  have h2 : WeakReach clockGraph (0:Fin 3) (2:Fin 3) :=
    .edge (Or.inr (Or.inl (by decide)))
  have hv := v.isLt
  have e : v.val=0 ∨ v.val=1 ∨ v.val=2 := by omega
  rcases e with e|e|e
  · have : v=(0:Fin 3) := Fin.ext e
    rw [this]; exact h0
  · have : v=(1:Fin 3) := Fin.ext e
    rw [this]; exact .refl _
  · have : v=(2:Fin 3) := Fin.ext e
    rw [this]; exact .trans h0 h2

theorem theta_weak_covered (As : List ThetaSpec)
    (v : Fin (appendComponents (As.map ThetaSpec.component)).size) :
    ∃ i : Fin As.length, WeakReach (appendComponents (As.map ThetaSpec.component)).graph (thetaPort As i) v := by
  induction As with
  | nil => exact Fin.elim0 v
  | cons S As ih =>
    change Fin (S.component.size+(appendComponents (As.map ThetaSpec.component)).size) at v
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · refine ⟨⟨0,by simp⟩,?_⟩
      exact weak_join_left (theta_weak_port S v)
    · obtain ⟨i,hi⟩ := ih v
      refine ⟨i.succ,?_⟩
      simpa [thetaPort,appendComponents,joinComponents] using weak_join_right (G := S.component.graph) hi

theorem nonclock_weak_covered (As : List ThetaSpec) (T : Nat) (pos : 0<T)
    (v : Fin (nonclock As T 0).size) :
    ∃ i : Fin (As.length+1), WeakReach (nonclock As T 0).graph (nonclockPort As T pos i) v := by
  change Fin (2*T+((appendComponents (As.map ThetaSpec.component)).size+0)) at v
  rcases fin_join_cases v with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact ⟨0,weak_join_left (mask_weak_port T pos z)⟩
  · rcases fin_join_cases z with ⟨z,rfl⟩|⟨z,rfl⟩
    · obtain ⟨i,hi⟩ := theta_weak_covered As z
      exact ⟨i.succ,weak_join_right (weak_join_left hi)⟩
    · exact Fin.elim0 z

theorem old_weak_covered (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (v : Fin (oldN As T)) :
    WeakReach (sparseGraph As T 0) (actualBridgeData As T pad pos).clockExit v ∨
    ∃ i : Fin (As.length+1), WeakReach (sparseGraph As T 0) ((actualBridgeData As T pad pos).port i) v := by
  rcases fin_join_cases v with ⟨c,rfl⟩|⟨z,rfl⟩
  · exact Or.inl (weak_join_left (clock_weak_exit c))
  · obtain ⟨i,hi⟩ := nonclock_weak_covered As T pos z
    exact Or.inr ⟨i,weak_join_right hi⟩

def extraRoot (k pad : Nat) : Fin (extraN k pad) := ⟨1,by simp [extraN] <;> omega⟩
def extraSink (k pad : Nat) : Fin (extraN k pad) := ⟨0,by simp [extraN]⟩
def extraC0 (k pad : Nat) : Fin (extraN k pad) := ⟨pad+1,by simp [extraN] <;> omega⟩
def extraAt (k pad : Nat) (i : Fin k) : Fin (extraN k pad) :=
  ⟨pad+2+i.val,by have := i.isLt; simp [extraN]; omega⟩

theorem bridge_positive_chain (G : Graph n) (D : BridgeData n k pad)
    (v : Fin (extraN k pad)) (hv : 0<v.val) :
    WeakReach (bridgeGraph G D) ((extraRoot k pad).natAdd n) (v.natAdd n) := by
  have all : ∀ j : Nat, ∀ h0 : 0<j, ∀ jn : j<extraN k pad,
    WeakReach (bridgeGraph G D) ((extraRoot k pad).natAdd n) ((⟨j,jn⟩:Fin (extraN k pad)).natAdd n) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro h0 jn
      by_cases he : j=1
      · subst j; exact .refl _
      · have p := ih (j-1) (by omega) (by omega) (by omega)
        have e : (bridgeGraph G D).red ((⟨j-1,by omega⟩:Fin (extraN k pad)).natAdd n)
            ((⟨j,jn⟩:Fin (extraN k pad)).natAdd n)=true := by
          rw [bridge_red_RR]
          simp [extraRed]; omega
        exact .trans p (.edge (Or.inl e))
  exact all v.val hv v.isLt

theorem bridge_extra_weak (G : Graph n) (D : BridgeData n k pad) (v : Fin (extraN k pad)) :
    WeakReach (bridgeGraph G D) ((extraRoot k pad).natAdd n) (v.natAdd n) := by
  by_cases h : 0<v.val
  · exact bridge_positive_chain G D v h
  · have eq : v=extraSink k pad := Fin.ext (by simp [extraSink]; omega)
    rw [eq]
    have rc := bridge_positive_chain G D (extraC0 k pad) (by simp [extraC0])
    have e : (bridgeGraph G D).blue ((extraC0 k pad).natAdd n) ((extraSink k pad).natAdd n)=true := by
      rw [bridge_blue_RR]
      simp [extraBlue,extraC0,extraSink]
    exact .trans rc (.edge (Or.inr (Or.inl e)))

theorem bridge_weak_connected (G : Graph n) (D : BridgeData n k pad)
    (covered : ∀ x, WeakReach G D.clockExit x ∨ ∃ i,WeakReach G (D.port i) x) :
    WeaklyConnected (bridgeGraph G D) := by
  have rootAll (x : Fin (n+extraN k pad)) : WeakReach (bridgeGraph G D) ((extraRoot k pad).natAdd n) x := by
    rcases fin_join_cases x with ⟨x,rfl⟩|⟨x,rfl⟩
    · rcases covered x with hx|⟨i,hi⟩
      · have s := bridge_extra_weak G D (extraSink k pad)
        have e : (bridgeGraph G D).red (D.clockExit.castAdd (extraN k pad)) ((extraSink k pad).natAdd n)=true := by simp [extraSink]
        exact .trans s (.trans (.edge (Or.inr (Or.inr (Or.inl e)))) (weak_bridge_left D hx))
      · have s := bridge_extra_weak G D (extraAt k pad i)
        have e : (bridgeGraph G D).blue ((extraAt k pad i).natAdd n) ((D.port i).castAdd (extraN k pad))=true := by
          simp only [bridge_blue_RL,toPort_iff]
          exact ⟨i,rfl,rfl⟩
        exact .trans s (.trans (.edge (Or.inr (Or.inl e))) (weak_bridge_left D hi))
    · exact bridge_extra_weak G D x
  intro u v
  exact .trans (weak_symm (rootAll u)) (rootAll v)

theorem connected_weakly_connected (As : List ThetaSpec) (T pad : Nat) (pos : 0<T) :
    WeaklyConnected (connectedGraph As T pad pos) :=
  bridge_weak_connected _ _ (old_weak_covered As T pad pos)

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.theta_weak_port
#print axioms ILR.G2Jan01.Sparse.connected_weakly_connected

