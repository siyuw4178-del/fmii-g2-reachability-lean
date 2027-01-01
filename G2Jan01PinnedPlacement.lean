
import G2Jan01PinnedBudget

open scoped BigOperators

namespace ILR.G2Pinned.Design
variable (J : Design)

def redFlowerRuns (q : Fin J.q) : List (Run J.R J.B) :=
  [J.flowerRedRun q (BNode.redU (J.ha q)), J.flowerRedRun q BNode.redHub] ++
    if h : 1 < J.r q then [J.flowerRedRun q (BNode.redV h (J.hb q))] else []

def blueFlowerRuns (q : Fin J.q) : List (Run J.B J.R) :=
  [J.flowerBlueRun q (BNode.blueU (J.ha q)), J.flowerBlueRun q (BNode.blueV (J.hr q) (J.hb q))]

def redMask? (i : Fin (3+2*J.T)) : Option (Run J.R J.B) :=
  letI : Decidable (maskIsRed i.val) := by unfold maskIsRed; infer_instance
  if h : maskIsRed i.val then some (J.maskRedRun i h) else none

def blueMask? (i : Fin (3+2*J.T)) : Option (Run J.B J.R) :=
  letI : Decidable (maskIsRed i.val) := by unfold maskIsRed; infer_instance
  if h : maskIsRed i.val then none else some (J.maskBlueRun i h)

def redRaw : List (Run J.R J.B) :=
  (List.finRange J.q).flatMap J.redFlowerRuns ++ (List.finRange (3+2*J.T)).filterMap J.redMask?
def blueRaw : List (Run J.B J.R) :=
  (List.finRange J.q).flatMap J.blueFlowerRuns ++ (List.finRange (3+2*J.T)).filterMap J.blueMask?

theorem redFlowerOk {q : Fin J.q} {G : Run J.R J.B} (h : G ∈ J.redFlowerRuns q) :
    G.len ≤ J.m ∧ Routing.PrivateHead G.head := by
  have ha := J.hua q
  have hr := J.hvb q
  have hm := J.hm
  unfold redFlowerRuns at h
  split at h <;> simp at h
  · rcases h with rfl | rfl | rfl
    · change J.a q-1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩
    · change 1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩
    · change J.r q-1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩
  · rcases h with rfl | rfl
    · change J.a q-1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩
    · change 1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩

theorem blueFlowerOk {q : Fin J.q} {G : Run J.B J.R} (h : G ∈ J.blueFlowerRuns q) :
    G.len ≤ J.m ∧ Routing.PrivateHead G.head := by
  have hb := J.hvb q
  have hm := J.hm
  simp [blueFlowerRuns] at h
  rcases h with rfl | rfl
  · change 1 ≤ J.m ∧ True
    exact ⟨by omega,trivial⟩
  · change J.b q ≤ J.m ∧ True
    exact ⟨by omega,trivial⟩

theorem redRawOk {G : Run J.R J.B} (h : G ∈ J.redRaw) :
    G.len ≤ J.m ∧ Routing.PrivateHead G.head := by
  rcases List.mem_append.mp h with h₁ | h₂
  · obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h₁
    exact J.redFlowerOk hq
  · obtain ⟨i,_,he⟩ := List.mem_filterMap.mp h₂
    unfold redMask? at he
    split at he
    · have he' := Option.some.inj he
      subst G
      have hm := J.hm
      change 1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩
    · cases he

theorem blueRawOk {G : Run J.B J.R} (h : G ∈ J.blueRaw) :
    G.len ≤ J.m ∧ Routing.PrivateHead G.head := by
  rcases List.mem_append.mp h with h₁ | h₂
  · obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h₁
    exact J.blueFlowerOk hq
  · obtain ⟨i,_,he⟩ := List.mem_filterMap.mp h₂
    unfold blueMask? at he
    split at he
    · cases he
    · have he' := Option.some.inj he
      subst G
      have hm := J.hm
      change 1 ≤ J.m ∧ True
      exact ⟨by omega,trivial⟩

def decreasing {P : Type} {R B : P → P → Prop} (l : List (Run R B)) : List (Run R B) :=
  l.mergeSort (fun x y => decide (y.len ≤ x.len))

theorem decreasing_mem {P : Type} {R B : P → P → Prop} (l : List (Run R B)) (v : Run R B) :
    v ∈ decreasing l ↔ v ∈ l := List.mem_mergeSort

@[simp] theorem decreasing_length {P : Type} {R B : P → P → Prop} (l : List (Run R B)) :
    (decreasing l).length=l.length := List.length_mergeSort _

theorem decreasing_get {P : Type} {R B : P → P → Prop} (l : List (Run R B))
    (i j : Fin (decreasing l).length) (h : i.val < j.val) :
    ((decreasing l).get j).len ≤ ((decreasing l).get i).len := by
  have hs : (decreasing l).Pairwise (fun a b => decide (b.len ≤ a.len) = true) :=
    List.sorted_mergeSort (le := fun (a b : Run R B) => decide (b.len ≤ a.len))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by simpa using Nat.le_total b.len a.len) l
  have hh := (List.pairwise_iff_getElem.mp hs) i.val j.val i.isLt j.isLt h
  exact of_decide_eq_true hh

/-- Place exactly one opposite-color jump at each specified depth. The two
offsets are the same across all retained runs on their corresponding spine. -/
def place (u v : Nat) : J.Routing where
  nr := J.D+v+(decreasing J.blueRaw).length
  nb := J.D+u+(decreasing J.redRaw).length
  hr := by have hd := J.expandD; omega
  mr := (decreasing J.redRaw).length
  mb := (decreasing J.blueRaw).length
  rd i := ⟨J.D+u+i.val-1,by have := i.isLt; omega⟩
  bd i := ⟨J.D+v+i.val-1,by have := i.isLt; omega⟩
  reds i := (decreasing J.redRaw).get i
  blues i := (decreasing J.blueRaw).get i
  rdFar i := by have hd := J.mask_ltD; dsimp; omega
  bdFar i := by have hd := J.mask_ltD; dsimp; omega
  rdInc _ _ h := by have hd := J.mask_ltD; dsimp; omega
  bdInc _ _ h := by have hd := J.mask_ltD; dsimp; omega
  redOrder := decreasing_get J.redRaw
  blueOrder := decreasing_get J.blueRaw
  redShort i := (J.redRawOk ((decreasing_mem _ _).1 (List.get_mem _ _))).1
  blueShort i := (J.blueRawOk ((decreasing_mem _ _).1 (List.get_mem _ _))).1

theorem place_heads (u v : Nat) :
    (∀ i, Routing.PrivateHead (((J.place u v).reds i).head)) ∧
    (∀ i, Routing.PrivateHead (((J.place u v).blues i).head)) :=
  ⟨fun _ => (J.redRawOk ((decreasing_mem _ _).1 (List.get_mem _ _))).2,
    fun _ => (J.blueRawOk ((decreasing_mem _ _).1 (List.get_mem _ _))).2⟩

theorem red_raw_covered (u v : Nat) {G : Run J.R J.B} (h : G ∈ J.redRaw) (t : Fin G.len) :
    ∃ (i : Fin (J.place u v).mr) (s : Fin ((J.place u v).reds i).len),
      ((J.place u v).reds i).item s = G.item t := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((decreasing_mem _ _).2 h)
  let k : Fin (J.place u v).mr := ⟨i,hi⟩
  have eq : (J.place u v).reds k = G := he
  refine ⟨k, ?_⟩
  rw [eq]
  exact ⟨t,rfl⟩

theorem blue_raw_covered (u v : Nat) {G : Run J.B J.R} (h : G ∈ J.blueRaw) (t : Fin G.len) :
    ∃ (i : Fin (J.place u v).mb) (s : Fin ((J.place u v).blues i).len),
      ((J.place u v).blues i).item s = G.item t := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((decreasing_mem _ _).2 h)
  let k : Fin (J.place u v).mb := ⟨i,hi⟩
  have eq : (J.place u v).blues k = G := he
  refine ⟨k, ?_⟩
  rw [eq]
  exact ⟨t,rfl⟩

theorem covers_place (u v : Nat) : (J.place u v).Covers := by
  constructor
  · intro j
    classical
    by_cases h : maskIsRed j.val
    · left
      apply J.red_raw_covered u v (G := J.maskRedRun j h) (t := ⟨0,by change 0 < 1; decide⟩)
      exact List.mem_append_right _
        (List.mem_filterMap.mpr ⟨j, by simp, by simp [redMask?,h]⟩)
    · right
      apply J.blue_raw_covered u v (G := J.maskBlueRun j h) (t := ⟨0,by change 0 < 1; decide⟩)
      exact List.mem_append_right _
        (List.mem_filterMap.mpr ⟨j, by simp, by simp [blueMask?,h]⟩)
  · intro i w
    rcases BNode.five_runs_cover (J.ha i) (J.hr i) (J.hb i) w with
      ⟨t,eq⟩ | ⟨h,t,eq⟩ | ⟨t,eq⟩ | ⟨t,eq⟩ | ⟨t,eq⟩
    · left
      rw [← eq]
      apply J.red_raw_covered u v (G := J.flowerRedRun i (BNode.redU (J.ha i))) (t := t)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,by simp [redFlowerRuns]⟩)
    · left
      rw [← eq]
      apply J.red_raw_covered u v (G := J.flowerRedRun i (BNode.redV h (J.hb i))) (t := t)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,by simp [redFlowerRuns,h]⟩)
    · left
      rw [← eq]
      apply J.red_raw_covered u v (G := J.flowerRedRun i BNode.redHub) (t := t)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,by simp [redFlowerRuns]⟩)
    · right
      rw [← eq]
      apply J.blue_raw_covered u v (G := J.flowerBlueRun i (BNode.blueU (J.ha i))) (t := t)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,by simp [blueFlowerRuns]⟩)
    · right
      rw [← eq]
      apply J.blue_raw_covered u v (G := J.flowerBlueRun i (BNode.blueV (J.hr i) (J.hb i))) (t := t)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,by simp [blueFlowerRuns]⟩)

theorem mask_total_count (l : List (Fin (3+2*J.T))) :
    (l.filterMap J.redMask?).length+(l.filterMap J.blueMask?).length=l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    classical
    by_cases h : maskIsRed i.val <;> simp [redMask?,blueMask?,h] <;> omega

theorem flatMap_length_le {P Q : Type} (f : P → List Q) (c : Nat) (l : List P)
    (h : ∀ u, (f u).length ≤ c) : (l.flatMap f).length ≤ c*l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
                   have ht := h a
                   omega

theorem route_count :
    J.redRaw.length+J.blueRaw.length ≤ 5*J.q+(3+2*J.T) := by
  have hro : ∀ q, (J.redFlowerRuns q).length ≤ 3 := by
    intro q
    unfold redFlowerRuns
    split <;> simp
  have hbo : ∀ q, (J.blueFlowerRuns q).length ≤ 2 := by
    intro q
    rfl
  have hr := flatMap_length_le J.redFlowerRuns 3 (List.finRange J.q) hro
  have hb := flatMap_length_le J.blueFlowerRuns 2 (List.finRange J.q) hbo
  have hm := J.mask_total_count (List.finRange (3+2*J.T))
  simp only [List.length_finRange] at hr hb hm
  simp only [redRaw,blueRaw,List.length_append]
  omega

theorem placed_state_upper (u v : Nat) :
    (J.place u v).stateSize ≤
      (∑ i : Fin J.q, (J.a i+J.r i+J.b i)) + 2*J.D + u+v+5*J.q+J.A+4*J.T+10 := by
  rw [Routing.state_size_formula]
  change J.D+v+(decreasing J.blueRaw).length+(J.D+u+(decreasing J.redRaw).length) +
    J.A+2*J.T+7+(∑ i : Fin J.q, (J.a i+J.r i+J.b i)) ≤ _
  simp only [decreasing_length]
  have h := J.route_count
  omega

end ILR.G2Pinned.Design

#print axioms ILR.G2Pinned.Design.decreasing_get
#print axioms ILR.G2Pinned.Design.place_heads
#print axioms ILR.G2Pinned.Design.covers_place
#print axioms ILR.G2Pinned.Design.route_count
#print axioms ILR.G2Pinned.Design.placed_state_upper

