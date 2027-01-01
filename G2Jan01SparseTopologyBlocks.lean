import G2Jan01SparseBridgeFinal
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card

namespace ILR.G2Jan01.Sparse

/-- A cyclic ordering of physical states, with four distinct alternating
endpoints prohibited. This is an explicit noncrossing polygon certificate,
not a new synonym for topological planarity. -/
structure PolygonOrder (G : Graph n) where
  key : Fin n → Nat
  injective : Function.Injective key
  bound : ∀ v, key v<n
  noCross : ∀ u v x y, UndirEdge G u x → UndirEdge G v y →
    key u<key v → key v<key x → key x<key y → False

def thetaKey (a v : Nat) : Nat := if v=0 then 0 else if v≤a then a+1-v else v

theorem thetaKey_involutive (a v : Nat) : thetaKey a (thetaKey a v)=v := by
  by_cases z : v=0
  · simp [thetaKey,z]
  · by_cases h : v≤a
    · simp [thetaKey,z,h,show a+1-v≠0 by omega,show a+1-v≤a by omega]
      omega
    · simp [thetaKey,z,h]

theorem thetaKey_bound (S : ThetaSpec) (v : Fin S.component.size) :
    thetaKey S.a v.val<S.component.size := by
  have hv := v.isLt
  have hb := S.shape.b4
  have hr := S.shape.r2
  change v.val<thetaN S.a S.b S.r at hv
  change _<thetaN S.a S.b S.r
  unfold thetaKey thetaN at *
  split <;> try omega
  split <;> omega

set_option maxHeartbeats 0 in
/-- Exact outer perimeter and the one chord o--t of the literal theta.
The order 0,a,a−1,...,1,a+1,...,N−1 is indexed by thetaKey. -/
theorem theta_perimeter_chord (S : ThetaSpec) (u v : Fin S.component.size) :
    UndirEdge S.component.graph u v ↔
      thetaKey S.a u.val+1=thetaKey S.a v.val ∨
      thetaKey S.a v.val+1=thetaKey S.a u.val ∨
      (thetaKey S.a u.val=0 ∧ thetaKey S.a v.val+1=S.component.size) ∨
      (thetaKey S.a v.val=0 ∧ thetaKey S.a u.val+1=S.component.size) ∨
      (thetaKey S.a u.val=0 ∧ thetaKey S.a v.val=S.a) ∨
      (thetaKey S.a v.val=0 ∧ thetaKey S.a u.val=S.a) := by
  have hu := u.isLt
  have hv := v.isLt
  have a := S.shape.a2
  have b := S.shape.b4
  have r := S.shape.r2
  have ra := S.shape.ra
  have rb := S.shape.rb
  change u.val<thetaN S.a S.b S.r at hu
  change v.val<thetaN S.a S.b S.r at hv
  unfold UndirEdge
  change ((literalTheta S.a S.b S.r).red u v=true ∨ (literalTheta S.a S.b S.r).blue u v=true ∨
          (literalTheta S.a S.b S.r).red v u=true ∨ (literalTheta S.a S.b S.r).blue v u=true) ↔ _
  rw [literal_exact_red,literal_exact_blue,literal_exact_red,literal_exact_blue]
  change _ ↔ thetaKey S.a u.val+1=thetaKey S.a v.val ∨
      thetaKey S.a v.val+1=thetaKey S.a u.val ∨
      (thetaKey S.a u.val=0 ∧ thetaKey S.a v.val+1=thetaN S.a S.b S.r) ∨
      (thetaKey S.a v.val=0 ∧ thetaKey S.a u.val+1=thetaN S.a S.b S.r) ∨
      (thetaKey S.a u.val=0 ∧ thetaKey S.a v.val=S.a) ∨
      (thetaKey S.a v.val=0 ∧ thetaKey S.a u.val=S.a)
  unfold redArc blueArc thetaN thetaKey at *
  by_cases hu0 : u.val=0 <;> by_cases hv0 : v.val=0 <;>
    by_cases hua : u.val≤S.a <;> by_cases hva : v.val≤S.a <;>
    simp [hu0,hv0,hua,hva] <;> omega

theorem theta_polygon (S : ThetaSpec) : Nonempty (PolygonOrder S.component.graph) := by
  refine ⟨⟨thetaKey S.a ∘ Fin.val,?_,thetaKey_bound S,?_⟩⟩
  · intro u v eq
    apply Fin.ext
    have he := congrArg (thetaKey S.a) eq
    simpa [Function.comp_def,thetaKey_involutive] using he
  · intro u v x y hx hy uv vx xy
    have ex := (theta_perimeter_chord S u x).mp hx
    have ey := (theta_perimeter_chord S v y).mp hy
    have hX := thetaKey_bound S x
    have hY := thetaKey_bound S y
    simp only [Function.comp_apply] at uv vx xy
    omega

/-- Width-two path decomposition constructed from the rank order where
every real edge is adjacent in that order or incident to rank-zero hub. -/
structure FanPath (G : Graph n) where
  key : Fin n→Nat
  inj : Function.Injective key
  bound : ∀ v, key v<n
  edge : ∀ u v, UndirEdge G u v →
    key u=0 ∨ key v=0 ∨ key u+1=key v ∨ key v+1=key u

def FanPath.bag {G : Graph n} (F : FanPath G) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => F.key v=0 ∨ F.key v=i.val ∨ F.key v=i.val+1)

theorem fan_mem {G : Graph n} (F : FanPath G) (i v : Fin n) :
    v∈F.bag i ↔ F.key v=0 ∨ F.key v=i.val ∨ F.key v=i.val+1 := by simp [FanPath.bag]

theorem fan_bag_small {G : Graph n} (F : FanPath G) (i : Fin n) :
    (F.bag i).card≤3 := by
  classical
  have sub : (F.bag i).image F.key ⊆ ({0,i.val,i.val+1}:Finset Nat) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    simpa using (fan_mem F i v).1 hv
  have sz : (({0,i.val,i.val+1}:Finset Nat)).card≤3 := by
    have h1 := Finset.card_insert_le 0 ({i.val,i.val+1}:Finset Nat)
    have h2 := Finset.card_insert_le i.val ({i.val+1}:Finset Nat)
    have h3 : ({i.val+1}:Finset Nat).card=1 := by simp
    omega
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ F.inj] at card
  omega

theorem fan_vertex_cover {G : Graph n} (F : FanPath G) (v : Fin n) :
    ∃ i, v∈F.bag i := ⟨⟨F.key v,F.bound v⟩,(fan_mem F _ v).2 (Or.inr (Or.inl rfl))⟩

theorem fan_edge_cover {G : Graph n} (F : FanPath G) (u v : Fin n) (h : UndirEdge G u v) :
    ∃ i, u∈F.bag i ∧ v∈F.bag i := by
  rcases F.edge u v h with e|e|e|e
  · obtain ⟨i,hi⟩ := fan_vertex_cover F v
    exact ⟨i,(fan_mem F i u).2 (Or.inl e),hi⟩
  · obtain ⟨i,hi⟩ := fan_vertex_cover F u
    exact ⟨i,hi,(fan_mem F i v).2 (Or.inl e)⟩
  · let i : Fin n := ⟨F.key u,F.bound u⟩
    exact ⟨i,(fan_mem F i u).2 (Or.inr (Or.inl rfl)),(fan_mem F i v).2 (Or.inr (Or.inr e.symm))⟩
  · let i : Fin n := ⟨F.key v,F.bound v⟩
    exact ⟨i,(fan_mem F i u).2 (Or.inr (Or.inr e.symm)),(fan_mem F i v).2 (Or.inr (Or.inl rfl))⟩

/-- Running intersection, i.e. all bags containing a real state form a
contiguous interval on the explicit path tree. -/
theorem fan_running_intersection {G : Graph n} (F : FanPath G) (u : Fin n) (i j k : Fin n)
    (hi : u∈F.bag i) (hk : u∈F.bag k) (ij : i.val≤j.val) (jk : j.val≤k.val) :
    u∈F.bag j := by
  rw [fan_mem] at hi hk ⊢
  omega

def thetaFan (S : ThetaSpec) : FanPath S.component.graph where
  key := thetaKey S.a ∘ Fin.val
  inj := by
    intro u v eq
    apply Fin.ext
    have he := congrArg (thetaKey S.a) eq
    simpa [Function.comp_def,thetaKey_involutive] using he
  bound := thetaKey_bound S
  edge := by
    intro u v h
    have e := (theta_perimeter_chord S u v).mp h
    simp
    omega

def maskFan (T : Nat) : FanPath (maskGraph T) where
  key := Fin.val
  inj := fun _ _ h => Fin.ext h
  bound := Fin.isLt
  edge := by
    intro u v h
    simp [UndirEdge,maskGraph] at h
    omega

def clockFan : FanPath clockGraph where
  key := Fin.val
  inj := fun _ _ h => Fin.ext h
  bound := Fin.isLt
  edge := by
    intro u v h
    simp [UndirEdge,clockGraph] at h
    omega

def extraBlock (k pad : Nat) : Graph (extraN k pad) := ⟨extraRed k pad,extraBlue k pad⟩
def extraFan (k pad : Nat) : FanPath (extraBlock k pad) where
  key := Fin.val
  inj := fun _ _ h => Fin.ext h
  bound := Fin.isLt
  edge := by
    intro u v h
    simp [UndirEdge,extraBlock,extraRed,extraBlue] at h
    omega

/-- Every physical theta, mask, clock, and paid spine+sinking z block has
an explicit width-two path decomposition in the original finite states. -/
theorem theta_width_two_certificate (S : ThetaSpec) :
    (∀ i, ((thetaFan S).bag i).card≤3) ∧
    (∀ v, ∃ i, v∈(thetaFan S).bag i) ∧
    (∀ u v, UndirEdge S.component.graph u v → ∃ i, u∈(thetaFan S).bag i ∧ v∈(thetaFan S).bag i) ∧
    ∀ u i j k, u∈(thetaFan S).bag i → u∈(thetaFan S).bag k → i.val≤j.val → j.val≤k.val → u∈(thetaFan S).bag j :=
  ⟨fan_bag_small _,fan_vertex_cover _,fan_edge_cover _,fan_running_intersection _⟩

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.theta_perimeter_chord
#print axioms ILR.G2Jan01.Sparse.theta_polygon
#print axioms ILR.G2Jan01.Sparse.fan_bag_small
#print axioms ILR.G2Jan01.Sparse.fan_edge_cover
#print axioms ILR.G2Jan01.Sparse.fan_running_intersection
#print axioms ILR.G2Jan01.Sparse.theta_width_two_certificate

