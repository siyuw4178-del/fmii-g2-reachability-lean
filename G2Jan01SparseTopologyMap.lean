import G2Jan01SparseTopologyGlue

namespace ILR.G2Jan01.Sparse

theorem map_path {α β : Type} (f : α↪β)
    {R : Fin n→Fin n→Prop} {B : Fin n→Finset α} {x : α} {i j : Fin n}
    (h : InBagsPath R B x i j) :
    InBagsPath R (fun i => (B i).map f) (f x) i j := by
  induction h with
  | refl h => exact .refl (Finset.mem_map.mpr ⟨_,h,rfl⟩)
  | step h g e => exact .step (Finset.mem_map.mpr ⟨_,h,rfl⟩) (Finset.mem_map.mpr ⟨_,g,rfl⟩) e
  | trans _ _ a b => exact .trans a b

def BagCertificate.map (B : BagCertificate α) (f : α↪β) : BagCertificate β where
  size := B.size
  tree := B.tree
  bags := fun i => (B.bags i).map f
  isTree := B.isTree
  width := fun i => by simpa using B.width i
  running := by
    intro v i j hi hj
    obtain ⟨x,hx,e⟩ := Finset.mem_map.mp hi
    obtain ⟨y,hy,e'⟩ := Finset.mem_map.mp hj
    have same := f.injective (e.trans e'.symm)
    subst y
    rw [←e]
    exact map_path f (B.running x i j hx hy)

theorem map_has_exact (B : BagCertificate α) (f : α↪β) (y : β) :
    (B.map f).has y ↔ ∃ x,B.has x ∧ f x=y := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx,e⟩ := Finset.mem_map.mp hi
    exact ⟨x,⟨i,hx⟩,e⟩
  · rintro ⟨x,⟨i,hx⟩,e⟩
    exact ⟨i,Finset.mem_map.mpr ⟨x,hx,e⟩⟩

theorem map_edge (B : BagCertificate α) (f : α↪β) (x y : α) (h : B.coversEdge x y) :
    (B.map f).coversEdge (f x) (f y) := by
  obtain ⟨i,hx,hy⟩ := h
  exact ⟨i,Finset.mem_map.mpr ⟨x,hx,rfl⟩,Finset.mem_map.mpr ⟨y,hy,rfl⟩⟩

structure PhysicalBlock (α : Type) where
  cert : BagCertificate α
  anchor : α
  anchorHas : cert.has anchor

def PhysicalBlock.map (B : PhysicalBlock α) (f : α↪β) : PhysicalBlock β :=
  ⟨B.cert.map f,f B.anchor,(map_has_exact B.cert f _).2 ⟨B.anchor,B.anchorHas,rfl⟩⟩

def blockDisjoint (A B : PhysicalBlock α) : Prop :=
  ∀ z, A.cert.has z→¬B.cert.has z

def block_from_fan {G : Graph n} (F : FanPath G) (pos : 0<n) (a : Fin n) : PhysicalBlock (Fin n) :=
  ⟨fanCertificate F pos,a,fan_vertex_cover F a⟩

def blockCover (G : Graph n) (L : List (PhysicalBlock (Fin n))) : Prop :=
  L.Pairwise blockDisjoint ∧
  (∀ v,∃ B∈L,B.cert.has v) ∧
  (∀ u v,UndirEdge G u v→∃ B∈L,B.cert.coversEdge u v)

theorem fan_block_cover {G : Graph n} (F : FanPath G) (pos : 0<n) (a : Fin n) :
    blockCover G [block_from_fan F pos a] := by
  exact ⟨by simp,fun v => ⟨block_from_fan F pos a,by simp,fan_vertex_cover F v⟩,
    fun u v h => ⟨block_from_fan F pos a,by simp,fan_edge_cover F u v h⟩⟩

def leftEmb (n m : Nat) : Fin n↪Fin (n+m) :=
  ⟨Fin.castAdd m,fun _ _ h => by
    apply Fin.ext
    have e := congrArg (fun q : Fin (n+m) => q.val) h
    exact e⟩
def rightEmb (n m : Nat) : Fin m↪Fin (n+m) :=
  ⟨Fin.natAdd n,fun _ _ h => by
    apply Fin.ext
    have e := congrArg (fun q : Fin (n+m) => q.val) h
    simp at e
    omega⟩

theorem map_disjoint (f : α↪β) {A B : PhysicalBlock α} (h : blockDisjoint A B) :
    blockDisjoint (A.map f) (B.map f) := by
  intro z hA hB
  obtain ⟨x,hx,ex⟩ := (map_has_exact A.cert f z).1 hA
  obtain ⟨y,hy,ey⟩ := (map_has_exact B.cert f z).1 hB
  have e := f.injective (ex.trans ey.symm)
  subst y
  exact h x hx hy

theorem joined_block_cover (G : Graph n) (H : Graph m)
    (A : List (PhysicalBlock (Fin n))) (B : List (PhysicalBlock (Fin m)))
    (a : blockCover G A) (b : blockCover H B) :
    blockCover (joinGraph G H) (A.map (fun C => C.map (leftEmb n m))++B.map (fun C => C.map (rightEmb n m))) := by
  obtain ⟨da,va,ea⟩ := a
  obtain ⟨db,vb,eb⟩ := b
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr (da.imp (fun h => map_disjoint _ h))
    · exact List.pairwise_map.mpr (db.imp (fun h => map_disjoint _ h))
    · intro X hx Y hy z hzX hzY
      obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
      obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hy
      obtain ⟨x,hx,ex⟩ := (map_has_exact X.cert (leftEmb n m) z).1 hzX
      obtain ⟨y,hy,ey⟩ := (map_has_exact Y.cert (rightEmb n m) z).1 hzY
      have e := congrArg Fin.val (ex.trans ey.symm)
      simp [leftEmb,rightEmb] at e
      have h := x.isLt
      omega
  · intro v
    rcases fin_join_cases v with ⟨x,rfl⟩|⟨y,rfl⟩
    · obtain ⟨C,hC,hv⟩ := va x
      exact ⟨C.map (leftEmb n m),List.mem_append_left _ (List.mem_map.mpr ⟨C,hC,rfl⟩),
        (map_has_exact _ _ _).2 ⟨x,hv,rfl⟩⟩
    · obtain ⟨C,hC,hv⟩ := vb y
      exact ⟨C.map (rightEmb n m),List.mem_append_right _ (List.mem_map.mpr ⟨C,hC,rfl⟩),
        (map_has_exact _ _ _).2 ⟨y,hv,rfl⟩⟩
  · intro u v h
    rcases fin_join_cases u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases fin_join_cases v with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp [UndirEdge,joinGraph] at h
    · obtain ⟨C,hC,hxy⟩ := ea x y h
      exact ⟨C.map (leftEmb n m),List.mem_append_left _ (List.mem_map.mpr ⟨C,hC,rfl⟩),map_edge _ _ _ _ hxy⟩
    · obtain ⟨C,hC,hxy⟩ := eb x y h
      exact ⟨C.map (rightEmb n m),List.mem_append_right _ (List.mem_map.mpr ⟨C,hC,rfl⟩),map_edge _ _ _ _ hxy⟩

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.BagCertificate.map
#print axioms ILR.G2Jan01.Sparse.joined_block_cover

