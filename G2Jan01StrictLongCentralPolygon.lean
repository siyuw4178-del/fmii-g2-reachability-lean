import G2Jan01StrictLongCentralCore

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X : Nat}
set_option maxHeartbeats 0

def polygonKey (d v : Nat) : Nat :=
  if v=3*d+1 then 2*d+1 else if 2*d+1≤v ∧ v≤3*d then v+1 else v

def Span (d a b : Nat) : Prop := a+1=b ∨
  (a=d ∧ b=3*d+2) ∨ (a=d+1 ∧ b=3*d+1) ∨
  (a=2*d ∧ b=2*d+2) ∨ (a=0 ∧ b=4*d+4)

theorem polygon_edges (hd : 3≤d) (u v : Fin (cost d X)) (e : UndirEdge (graph d X) u v) :
    Span d (polygonKey d u.val) (polygonKey d v.val) ∨
      Span d (polygonKey d v.val) (polygonKey d u.val) := by
  unfold UndirEdge at e
  rcases e with e|e|e|e
  · rw [actual_red] at e
    unfold R at e
    unfold Span polygonKey
    rcases e with e|e|e|e|e|e <;> split_ifs <;> omega
  · rw [actual_blue] at e
    unfold B at e
    unfold Span polygonKey
    rcases e with e|e|e|e|e|e|e|e <;> split_ifs <;> omega
  · rw [actual_red] at e
    unfold R at e
    unfold Span polygonKey
    rcases e with e|e|e|e|e|e <;> split_ifs <;> omega
  · rw [actual_blue] at e
    unfold B at e
    unfold Span polygonKey
    rcases e with e|e|e|e|e|e|e|e <;> split_ifs <;> omega

theorem polygon_certified (hd : 3≤d) : OuterPolygonCertified (graph d X) := by
  refine ⟨⟨fun v=>polygonKey d v.val,?_,?_,?_⟩⟩
  · intro u v eq
    apply Fin.ext
    change polygonKey d u.val=polygonKey d v.val at eq
    unfold polygonKey at eq
    split_ifs at eq <;> omega
  · intro v
    have h := v.isLt
    change polygonKey d v.val<cost d X
    unfold polygonKey cost at *
    split_ifs <;> omega
  · intro u v x y e f h g j
    change polygonKey d u.val<polygonKey d v.val at h
    change polygonKey d v.val<polygonKey d x.val at g
    change polygonKey d x.val<polygonKey d y.val at j
    rcases polygon_edges hd u x e with e|e <;> rcases polygon_edges hd v y f with f|f
    all_goals unfold Span at e f
    all_goals rcases e with e|e|e|e|e <;> rcases f with f|f|f|f|f <;> omega

/-- Path of bags over an active subset of the true states. The hub,
rank and rank+1 formulation is a fan triangulation with no virtual
vertices in the bags. -/
structure ActiveFan (N : Nat) where
  active : Fin N → Prop
  key : Fin N→Nat
  inj : ∀ u v,active u→active v→key u=key v→u=v
  bound : ∀ v,active v→key v<N

noncomputable def ActiveFan.bag (F : ActiveFan N) (i : Fin N) : Finset (Fin N) := by
  classical exact Finset.univ.filter (fun v=>F.active v ∧
    (F.key v=0 ∨ F.key v=i.val ∨ F.key v=i.val+1))

theorem active_fan_mem (F : ActiveFan N) (i v : Fin N) :
    v∈F.bag i ↔ F.active v ∧ (F.key v=0 ∨ F.key v=i.val ∨ F.key v=i.val+1) := by
  classical simp [ActiveFan.bag]

theorem active_fan_card (F : ActiveFan N) (i : Fin N) : (F.bag i).card≤3 := by
  classical
  have inj : Set.InjOn F.key (↑(F.bag i) : Set (Fin N)) := by
    intro u hu v hv e
    exact F.inj u v ((active_fan_mem F i u).mp hu).1 ((active_fan_mem F i v).mp hv).1 e
  have sub : (F.bag i).image F.key ⊆ ({0,i.val,i.val+1}:Finset Nat) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    simpa using ((active_fan_mem F i v).mp hv).2
  have sz : (({0,i.val,i.val+1}:Finset Nat)).card≤3 := by
    have h1 := Finset.card_insert_le 0 ({i.val,i.val+1}:Finset Nat)
    have h2 := Finset.card_insert_le i.val ({i.val+1}:Finset Nat)
    have h3 : ({i.val+1}:Finset Nat).card=1 := by simp
    omega
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at card
  omega

theorem active_fan_interval (F : ActiveFan N) (v : Fin N) (i j k : Fin N)
    (hi : v∈F.bag i) (hk : v∈F.bag k) (ij : i.val≤j.val) (jk : j.val≤k.val) :
    v∈F.bag j := by
  rw [active_fan_mem] at hi hk ⊢
  exact ⟨hi.1,by have h1 := hi.2;have h2 := hk.2;omega⟩

theorem active_fan_inside (F : ActiveFan N) (v : Fin N) (i j : Fin N)
    (hi : v∈F.bag i) (hj : v∈F.bag j) :
    InBagsPath pathEdge F.bag v i j := by
  have ordered : ∀ k : Nat,∀ a b : Fin N,b.val=a.val+k→v∈F.bag a→v∈F.bag b→InBagsPath pathEdge F.bag v a b := by
    intro k
    induction k with
    | zero=>
      intro a b eq ha hb
      have e : a=b := Fin.ext (by omega)
      subst b
      exact .refl ha
    | succ k ih=>
      intro a b eq ha hb
      let c : Fin N := ⟨a.val+1,by have := b.isLt;omega⟩
      have hc := active_fan_interval F v a c b ha hb (by simp [c]) (by dsimp [c];omega)
      exact .trans (.step ha hc (Or.inl rfl)) (ih c b (by dsimp [c];omega) hc hb)
  by_cases h : i.val≤j.val
  · exact ordered (j.val-i.val) i j (by omega) hi hj
  · exact path_inside_symm (ordered (i.val-j.val) j i (by omega) hj hi)

noncomputable def activeCertificate (F : ActiveFan N) (pos : 0<N) : BagCertificate (Fin N) :=
  ⟨N,pathEdge,F.bag,.path N pos,active_fan_card F,active_fan_inside F⟩

theorem active_has (F : ActiveFan N) (pos : 0<N) (v : Fin N) :
    (activeCertificate F pos).has v ↔ F.active v := by
  constructor
  · rintro ⟨i,hi⟩
    exact ((active_fan_mem F i v).mp hi).1
  · intro h
    exact ⟨⟨F.key v,F.bound v h⟩,(active_fan_mem F _ v).mpr ⟨h,Or.inr (Or.inl rfl)⟩⟩

theorem active_edges (F : ActiveFan N) (pos : 0<N) (u v : Fin N)
    (hu : F.active u) (hv : F.active v)
    (e : F.key u=0 ∨ F.key v=0 ∨ F.key u+1=F.key v ∨ F.key v+1=F.key u) :
    (activeCertificate F pos).coversEdge u v := by
  rcases e with e|e|e|e
  · obtain ⟨i,hi⟩ := (active_has F pos v).mpr hv
    exact ⟨i,(active_fan_mem F i u).mpr ⟨hu,Or.inl e⟩,hi⟩
  · obtain ⟨i,hi⟩ := (active_has F pos u).mpr hu
    exact ⟨i,hi,(active_fan_mem F i v).mpr ⟨hv,Or.inl e⟩⟩
  · let i : Fin N := ⟨F.key u,F.bound u hu⟩
    exact ⟨i,(active_fan_mem F i u).mpr ⟨hu,Or.inr (Or.inl rfl)⟩,
      (active_fan_mem F i v).mpr ⟨hv,Or.inr (Or.inr e.symm)⟩⟩
  · let i : Fin N := ⟨F.key v,F.bound v hv⟩
    exact ⟨i,(active_fan_mem F i u).mpr ⟨hu,Or.inr (Or.inr e.symm)⟩,
      (active_fan_mem F i v).mpr ⟨hv,Or.inr (Or.inl rfl)⟩⟩

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.polygon_certified
#print axioms ILR.G2Jan01.Strict.LongCentral.activeCertificate
#print axioms ILR.G2Jan01.Strict.LongCentral.active_edges

