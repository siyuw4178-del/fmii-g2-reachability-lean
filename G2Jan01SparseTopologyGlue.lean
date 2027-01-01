import G2Jan01SparseTopologyBlocks

namespace ILR.G2Jan01.Sparse

/-- Exact bag-tree edge relation: two disjoint trees and one bridge. -/
def treeJoin (R : Fin n→Fin n→Prop) (S : Fin m→Fin m→Prop) (a : Fin n) (b : Fin m) :
    Fin (n+m)→Fin (n+m)→Prop :=
  fun u v => Fin.addCases
    (fun x => Fin.addCases (R x) (fun y => x=a ∧ y=b) v)
    (fun y => Fin.addCases (fun x => x=a ∧ y=b) (S y) v) u

def pathEdge (i j : Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val

/-- Explicit combinatorial certificate of an actual finite tree: a nonempty
path, or a bridge join of two already disjoint certified trees. It gives
the bag-tree edges exactly, rather than merely naming a 'tree'. -/
inductive BagTree : (n : Nat) → (Fin n→Fin n→Prop) → Prop
  | path (n : Nat) (h : 0<n) : BagTree n pathEdge
  | join {n m : Nat} {R : Fin n→Fin n→Prop} {S : Fin m→Fin m→Prop}
      (a : Fin n) (b : Fin m) : BagTree n R → BagTree m S → BagTree (n+m) (treeJoin R S a b)

inductive InBagsPath {α : Type} (R : Fin n→Fin n→Prop)
    (bags : Fin n→Finset α) (v : α) : Fin n→Fin n→Prop
  | refl {i} : v∈bags i → InBagsPath R bags v i i
  | step {i j} : v∈bags i → v∈bags j → R i j → InBagsPath R bags v i j
  | trans {i j k} : InBagsPath R bags v i j → InBagsPath R bags v j k → InBagsPath R bags v i k

structure BagCertificate (α : Type) where
  size : Nat
  tree : Fin size→Fin size→Prop
  bags : Fin size→Finset α
  isTree : BagTree size tree
  width : ∀ i, (bags i).card≤3
  running : ∀ v i j, v∈bags i → v∈bags j → InBagsPath tree bags v i j

def BagCertificate.has (C : BagCertificate α) (v : α) : Prop := ∃ i, v∈C.bags i
def BagCertificate.coversEdge (C : BagCertificate α) (u v : α) : Prop :=
  ∃ i, u∈C.bags i ∧ v∈C.bags i

theorem path_inside_symm {α : Type} {n : Nat} {B : Fin n→Finset α} {v : α} {i j : Fin n}
    (h : InBagsPath pathEdge B v i j) : InBagsPath pathEdge B v j i := by
  induction h with
  | refl h => exact .refl h
  | step h g e => exact .step g h e.symm
  | trans _ _ a b => exact .trans b a

theorem fan_path_inside {G : Graph n} (F : FanPath G) (v : Fin n)
    (i j : Fin n) (hi : v∈F.bag i) (hj : v∈F.bag j) :
    InBagsPath pathEdge F.bag v i j := by
  have ordered : ∀ d : Nat, ∀ a b : Fin n, b.val=a.val+d → v∈F.bag a → v∈F.bag b →
      InBagsPath pathEdge F.bag v a b := by
    intro d
    induction d with
    | zero =>
      intro a b he ha hb
      have e : a=b := Fin.ext (by omega)
      subst b
      exact .refl ha
    | succ d ih =>
      intro a b he ha hb
      let c : Fin n := ⟨a.val+1,by have := b.isLt; omega⟩
      have hc := fan_running_intersection F v a c b ha hb (by simp [c]) (by dsimp [c]; omega)
      exact .trans (.step ha hc (Or.inl rfl)) (ih c b (by dsimp [c]; omega) hc hb)
  by_cases e : i.val≤j.val
  · exact ordered (j.val-i.val) i j (by omega) hi hj
  · exact path_inside_symm (ordered (i.val-j.val) j i (by omega) hj hi)

/-- Actual path-tree decomposition of each fan block. -/
def fanCertificate {G : Graph n} (F : FanPath G) (pos : 0<n) : BagCertificate (Fin n) :=
  ⟨n,pathEdge,F.bag,.path n pos,fan_bag_small F,fan_path_inside F⟩

def joinedBags (B : Fin n→Finset α) (C : Fin m→Finset α) : Fin (n+m)→Finset α :=
  fun i => Fin.addCases B C i

@[simp] theorem treeJoin_LL (R : Fin n→Fin n→Prop) (S : Fin m→Fin m→Prop) (a : Fin n) (b : Fin m) (i j : Fin n) :
    treeJoin R S a b (i.castAdd m) (j.castAdd m) ↔ R i j := by simp [treeJoin]
@[simp] theorem treeJoin_RR (R : Fin n→Fin n→Prop) (S : Fin m→Fin m→Prop) (a : Fin n) (b : Fin m) (i j : Fin m) :
    treeJoin R S a b (i.natAdd n) (j.natAdd n) ↔ S i j := by simp [treeJoin,Fin.addCases_right]
@[simp] theorem joinedBags_LL (B : Fin n→Finset α) (C : Fin m→Finset α) (i : Fin n) :
    joinedBags B C (i.castAdd m)=B i := by simp [joinedBags]
@[simp] theorem joinedBags_RR (B : Fin n→Finset α) (C : Fin m→Finset α) (i : Fin m) :
    joinedBags B C (i.natAdd n)=C i := by simp [joinedBags,Fin.addCases_right]

theorem inside_join_left {B : Fin n→Finset α} {C : Fin m→Finset α}
    {R : Fin n→Fin n→Prop} {S : Fin m→Fin m→Prop} {a : Fin n} {b : Fin m}
    {v : α} {i j : Fin n} (h : InBagsPath R B v i j) :
    InBagsPath (treeJoin R S a b) (joinedBags B C) v (i.castAdd m) (j.castAdd m) := by
  induction h with
  | refl h => exact .refl (by simpa using h)
  | step h g e => exact .step (by simpa using h) (by simpa using g) (by simpa using e)
  | trans _ _ h g => exact .trans h g

theorem inside_join_right {B : Fin n→Finset α} {C : Fin m→Finset α}
    {R : Fin n→Fin n→Prop} {S : Fin m→Fin m→Prop} {a : Fin n} {b : Fin m}
    {v : α} {i j : Fin m} (h : InBagsPath S C v i j) :
    InBagsPath (treeJoin R S a b) (joinedBags B C) v (i.natAdd n) (j.natAdd n) := by
  induction h with
  | refl h => exact .refl (by simpa using h)
  | step h g e => exact .step (by simpa using h) (by simpa using g) (by simpa using e)
  | trans _ _ h g => exact .trans h g

/-- Exact tree gluing including connected bag occurrence sets. Any state
shared by both decompositions must be in the two glued endpoint bags. -/
def joinCertificate (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (separator : ∀ v, L.has v → R.has v → v∈L.bags a ∧ v∈R.bags b) : BagCertificate α where
  size := L.size+R.size
  tree := treeJoin L.tree R.tree a b
  bags := joinedBags L.bags R.bags
  isTree := .join a b L.isTree R.isTree
  width := by
    intro i
    rcases fin_join_cases i with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa using L.width i
    · simpa using R.width i
  running := by
    intro v i j hi hj
    rcases fin_join_cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases fin_join_cases j with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp at hi hj
    · exact inside_join_left (L.running v i j hi hj)
    · obtain ⟨ha,hb⟩ := separator v ⟨i,hi⟩ ⟨j,hj⟩
      have h := inside_join_left (R := L.tree) (S := R.tree) (a := a) (b := b) (C := R.bags) (L.running v i a hi ha)
      have g := inside_join_right (R := L.tree) (S := R.tree) (a := a) (b := b) (B := L.bags) (R.running v b j hb hj)
      have e : treeJoin L.tree R.tree a b (a.castAdd R.size) (b.natAdd L.size) := by simp [treeJoin,Fin.addCases_right]
      exact .trans h (.trans (.step (by simpa using ha) (by simpa using hb) e) g)
    · obtain ⟨ha,hb⟩ := separator v ⟨j,hj⟩ ⟨i,hi⟩
      have h := inside_join_right (R := L.tree) (S := R.tree) (a := a) (b := b) (B := L.bags) (R.running v i b hi hb)
      have g := inside_join_left (R := L.tree) (S := R.tree) (a := a) (b := b) (C := R.bags) (L.running v a j ha hj)
      have e : treeJoin L.tree R.tree a b (b.natAdd L.size) (a.castAdd R.size) := by simp [treeJoin,Fin.addCases_right]
      exact .trans h (.trans (.step (by simpa using hb) (by simpa using ha) e) g)
    · exact inside_join_right (R.running v i j hi hj)

theorem join_has_left (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (sep) {v : α} (h : L.has v) : (joinCertificate L R a b sep).has v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.castAdd R.size,by simpa [joinCertificate] using hi⟩

theorem join_has_right (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (sep) {v : α} (h : R.has v) : (joinCertificate L R a b sep).has v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.natAdd L.size,by simpa [joinCertificate] using hi⟩

theorem join_has_exact (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (sep) (v : α) : (joinCertificate L R a b sep).has v ↔ L.has v ∨ R.has v := by
  constructor
  · rintro ⟨i,hi⟩
    change Fin (L.size+R.size) at i
    rcases fin_join_cases i with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inl ⟨i,by simpa [joinCertificate] using hi⟩
    · exact Or.inr ⟨i,by simpa [joinCertificate] using hi⟩
  · rintro (h|h)
    · exact join_has_left L R a b sep h
    · exact join_has_right L R a b sep h

theorem join_edge_left (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (sep) {u v : α} (h : L.coversEdge u v) : (joinCertificate L R a b sep).coversEdge u v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.castAdd R.size,by simpa [joinCertificate] using hi⟩

theorem join_edge_right (L R : BagCertificate α) (a : Fin L.size) (b : Fin R.size)
    (sep) {u v : α} (h : R.coversEdge u v) : (joinCertificate L R a b sep).coversEdge u v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.natAdd L.size,by simpa [joinCertificate] using hi⟩

def bridgeBag (u v : α) [DecidableEq α] : BagCertificate α where
  size := 1
  tree := pathEdge
  bags := fun _ => {u,v}
  isTree := .path 1 (by decide)
  width := by
    intro _
    have h := Finset.card_insert_le u ({v}:Finset α)
    simp at h
    omega
  running := by
    intro z i j hi hj
    have e : i=j := Subsingleton.elim _ _
    subst j
    exact .refl hi

/-- A single physical bridge joins disjoint pieces by placing exactly one
new size-2 bag {u,v} between the two endpoint-containing old bags. The
two new bag-tree edges preserve true running intersection. -/
theorem attach_bridge_certificate [DecidableEq α] (L R : BagCertificate α)
    (u v : α) (a : Fin L.size) (b : Fin R.size)
    (ha : u∈L.bags a) (hb : v∈R.bags b)
    (disj : ∀ z,L.has z → ¬R.has z) :
    ∃ C : BagCertificate α,
      (∀ z,C.has z ↔ L.has z ∨ R.has z) ∧
      (∀ x y,L.coversEdge x y ∨ R.coversEdge x y → C.coversEdge x y) ∧ C.coversEdge u v := by
  let B := bridgeBag u v
  let b0 : Fin B.size := ⟨0,by change 0<1; decide⟩
  have sep1 : ∀ z,L.has z → B.has z → z∈L.bags a ∧ z∈B.bags b0 := by
    intro z hL hB
    obtain ⟨i,hi⟩ := hB
    change z∈({u,v}:Finset α) at hi
    change z∈L.bags a ∧ z∈({u,v}:Finset α)
    rcases Finset.mem_insert.mp hi with he | h
    · subst z
      exact ⟨ha,by simp⟩
    · have e : z=v := Finset.mem_singleton.mp h
      subst z
      exact False.elim (disj v hL ⟨b,hb⟩)
  let LB := joinCertificate L B a b0 sep1
  let bi : Fin LB.size := b0.natAdd L.size
  have sep2 : ∀ z,LB.has z → R.has z → z∈LB.bags bi ∧ z∈R.bags b := by
    intro z hLB hR
    rcases (join_has_exact L B a b0 sep1 z).mp hLB with hL|hB
    · exact False.elim (disj z hL hR)
    · obtain ⟨i,hi⟩ := hB
      change z∈({u,v}:Finset α) at hi
      rcases Finset.mem_insert.mp hi with he | h
      · subst z
        exact False.elim (disj u ⟨a,ha⟩ hR)
      · have e : z=v := Finset.mem_singleton.mp h
        subst z
        exact ⟨by simp [LB,bi,joinCertificate,B,bridgeBag],hb⟩
  let C := joinCertificate LB R bi b sep2
  refine ⟨C,?_,?_,?_⟩
  · intro z
    rw [show C.has z ↔ LB.has z ∨ R.has z from join_has_exact LB R bi b sep2 z]
    rw [show LB.has z ↔ L.has z ∨ B.has z from join_has_exact L B a b0 sep1 z]
    constructor
    · rintro ((h|h)|h)
      · exact Or.inl h
      · obtain ⟨i,hi⟩ := h
        change z∈({u,v}:Finset α) at hi
        rcases Finset.mem_insert.mp hi with he | e
        · subst z
          exact Or.inl ⟨a,ha⟩
        · have e' : z=v := Finset.mem_singleton.mp e
          subst z
          exact Or.inr ⟨b,hb⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  · intro x y h
    rcases h with h|h
    · exact join_edge_left LB R bi b sep2 (join_edge_left L B a b0 sep1 h)
    · exact join_edge_right LB R bi b sep2 h
  · apply join_edge_left LB R bi b sep2
    apply join_edge_right L B a b0 sep1
    exact ⟨b0,by simp [B,bridgeBag],by simp [B,bridgeBag]⟩

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.fan_path_inside
#print axioms ILR.G2Jan01.Sparse.joinCertificate
#print axioms ILR.G2Jan01.Sparse.attach_bridge_certificate

