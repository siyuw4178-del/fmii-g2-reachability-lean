import G2Jan01StrictCore

namespace ILR.G2Jan01.Strict
open Sparse
variable {n m : Nat}
variable {G : Graph n} {H : Graph m}

theorem undirected_symm {G : Graph n} {u v : Fin n} :
    UndirEdge G u v → UndirEdge G v u := by
  unfold UndirEdge
  tauto

/-- Actual cyclic rotation of a noncrossing finite order. The cut c may
equal n, in which case the order is unchanged. A reflection/width-two
assumption is not used. -/
def rotatePolygon {G : Graph n} (F : PolygonOrder G) (c : Nat) (hc : c≤n) :
    PolygonOrder G where
  key v := if F.key v<c then F.key v+n-c else F.key v-c
  injective := by
    intro u v eq
    apply F.injective
    have hu := F.bound u
    have hv := F.bound v
    by_cases uC : F.key u<c <;> by_cases vC : F.key v<c <;>
      simp [uC,vC] at eq <;> omega
  bound := by
    intro u
    have hu := F.bound u
    by_cases uC : F.key u<c <;> simp [uC] <;> omega
  noCross := by
    intro u v x y ux vy uv vx xy
    have hu := F.bound u
    have hv := F.bound v
    have hx := F.bound x
    have hy := F.bound y
    by_cases uC : F.key u<c <;> by_cases vC : F.key v<c <;>
      by_cases xC : F.key x<c <;> by_cases yC : F.key y<c <;>
      simp [uC,vC,xC,yC] at uv vx xy <;>
      first
        | omega
        | exact F.noCross u v x y ux vy (by omega) (by omega) (by omega)
        | exact F.noCross v x y u vy (undirected_symm ux) (by omega) (by omega) (by omega)
        | exact F.noCross x y u v (undirected_symm ux) (undirected_symm vy) (by omega) (by omega) (by omega)
        | exact F.noCross y u v x (undirected_symm vy) ux (by omega) (by omega) (by omega)

def lastPort {G : Graph n} (F : PolygonOrder G) (a : Fin n) : PolygonOrder G :=
  rotatePolygon F (F.key a+1) (by have := F.bound a; omega)

def firstPort {G : Graph n} (F : PolygonOrder G) (a : Fin n) : PolygonOrder G :=
  rotatePolygon F (F.key a) (F.bound a).le

theorem last_port_key {G : Graph n} (F : PolygonOrder G) (a : Fin n) :
    (lastPort F a).key a+1=n := by
  have := F.bound a
  simp [lastPort,rotatePolygon]
  omega

theorem first_port_key {G : Graph n} (F : PolygonOrder G) (a : Fin n) :
    (firstPort F a).key a=0 := by
  simp [firstPort,rotatePolygon]

/-- Literal two colored graph blocks and exactly one state bridge arc.
The bridge is directed from the left block to the right, with either
specified color. No fresh state is introduced. -/
def oneBridgeGraph (G : Graph n) (H : Graph m) (a : Fin n) (b : Fin m) (red : Bool) :
    Graph (n+m) :=
  ⟨fun u v => (joinGraph G H).red u v ||
      decide (u=a.castAdd m ∧ v=b.natAdd n ∧ red=true),
   fun u v => (joinGraph G H).blue u v ||
      decide (u=a.castAdd m ∧ v=b.natAdd n ∧ red=false)⟩

/-- The complete underlying undirected edge set of this graph. -/
theorem left_right_ne (u : Fin n) (v : Fin m) : u.castAdd m ≠ v.natAdd n := by
  intro e
  have h := congrArg Fin.val e
  simp at h
  have hu := u.isLt
  omega

theorem right_left_ne (u : Fin n) (v : Fin m) : v.natAdd n ≠ u.castAdd m :=
  Ne.symm (left_right_ne u v)

theorem oneBridge_edge_cases (G : Graph n) (H : Graph m) (a : Fin n) (b : Fin m)
    (red : Bool) (u v : Fin (n+m)) (h : UndirEdge (oneBridgeGraph G H a b red) u v) :
    (∃ x y : Fin n,u=x.castAdd m ∧ v=y.castAdd m ∧ UndirEdge G x y) ∨
    (∃ x y : Fin m,u=x.natAdd n ∧ v=y.natAdd n ∧ UndirEdge H x y) ∨
    (u=a.castAdd m ∧ v=b.natAdd n) ∨
    (v=a.castAdd m ∧ u=b.natAdd n) := by
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · left
    refine ⟨u,v,rfl,rfl,?_⟩
    simpa [oneBridgeGraph,UndirEdge,joinGraph,left_right_ne,right_left_ne] using h
  · right;right;left
    cases red <;> simp [oneBridgeGraph,UndirEdge,joinGraph,left_right_ne,right_left_ne] at h ⊢ <;> tauto
  · right;right;right
    cases red <;> simp [oneBridgeGraph,UndirEdge,joinGraph,left_right_ne,right_left_ne] at h ⊢ <;> tauto
  · right;left
    refine ⟨u,v,rfl,rfl,?_⟩
    simpa [oneBridgeGraph,UndirEdge,joinGraph,left_right_ne,right_left_ne] using h

def joinedPolygonKey (F : PolygonOrder G) (P : PolygonOrder H) (a : Fin n) (b : Fin m) :
    Fin (n+m)→Nat :=
  fun v=>Fin.addCases (lastPort F a).key (fun w=>n+(firstPort P b).key w) v

@[simp] theorem joined_key_left (F : PolygonOrder G) (P : PolygonOrder H)
    (a : Fin n) (b : Fin m) (u : Fin n) :
    joinedPolygonKey F P a b (u.castAdd m)=(lastPort F a).key u := by
  simp [joinedPolygonKey]

@[simp] theorem joined_key_right (F : PolygonOrder G) (P : PolygonOrder H)
    (a : Fin n) (b : Fin m) (u : Fin m) :
    joinedPolygonKey F P a b (u.natAdd n)=n+(firstPort P b).key u := by
  simp [joinedPolygonKey,Fin.addCases_right]

/-- Bridge gluing preserves the actual whole-graph convex polygon
noncrossing certificate, not just the weaker treewidth conclusion.
The bridge endpoints are adjacent in the new cyclic order. -/
def bridgePolygon (F : PolygonOrder G) (P : PolygonOrder H) (a : Fin n) (b : Fin m)
    (red : Bool) : PolygonOrder (oneBridgeGraph G H a b red) where
  key := joinedPolygonKey F P a b
  injective := by
    intro u v e
    rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    simp only [joined_key_left,joined_key_right] at e
    · exact congrArg (Fin.castAdd m) ((lastPort F a).injective e)
    · have hu := (lastPort F a).bound u
      omega
    · have hv := (lastPort F a).bound v
      omega
    · exact congrArg (Fin.natAdd n) ((firstPort P b).injective (by omega))
  bound := by
    intro v
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    simp only [joined_key_left,joined_key_right]
    · have h := (lastPort F a).bound v
      omega
    · have h := (firstPort P b).bound v
      omega
  noCross := by
    intro u v x y ux vy uv vx xy
    rcases oneBridge_edge_cases G H a b red u x ux with
       ⟨u',x',rfl,rfl,hux⟩|⟨u',x',rfl,rfl,hux⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases oneBridge_edge_cases G H a b red v y vy with
         ⟨v',y',rfl,rfl,hvy⟩|⟨v',y',rfl,rfl,hvy⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [joined_key_left] at uv vx xy
        exact (lastPort F a).noCross _ _ _ _ hux hvy uv vx xy
      · simp only [joined_key_left,joined_key_right] at uv vx xy
        have h := (lastPort F a).bound x'
        omega
      · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
        have h := last_port_key F a
        have hx := (lastPort F a).bound x'
        omega
      · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
        have h := (lastPort F a).bound x'
        omega
    · rcases oneBridge_edge_cases G H a b red v y vy with
         ⟨v',y',rfl,rfl,hvy⟩|⟨v',y',rfl,rfl,hvy⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [joined_key_left,joined_key_right] at uv vx xy
        have h := (lastPort F a).bound v'
        omega
      · simp only [joined_key_right] at uv vx xy
        exact (firstPort P b).noCross _ _ _ _ hux hvy (by omega) (by omega) (by omega)
      · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
        have h := (lastPort F a).bound a
        omega
      · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
        omega
    · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
      have h := last_port_key F a
      omega
    · simp only [joined_key_left,joined_key_right,first_port_key] at uv vx xy
      have h := last_port_key F a
      omega

theorem bridge_outer_polygon {G : Graph n} {H : Graph m}
    (F : OuterPolygonCertified G) (P : OuterPolygonCertified H) (a : Fin n) (b : Fin m)
    (red : Bool) : OuterPolygonCertified (oneBridgeGraph G H a b red) :=
  F.elim fun f=>P.elim fun p=>⟨bridgePolygon f p a b red⟩

end ILR.G2Jan01.Strict

#print axioms ILR.G2Jan01.Strict.rotatePolygon
#print axioms ILR.G2Jan01.Strict.oneBridge_edge_cases
#print axioms ILR.G2Jan01.Strict.bridgePolygon
#print axioms ILR.G2Jan01.Strict.bridge_outer_polygon

