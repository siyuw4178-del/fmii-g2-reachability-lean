
import G2Jan01PinnedMain

namespace ILR.G2Pinned
namespace Design
variable {J : Design}

structure Routing (J : Design) where
  nr : Nat
  nb : Nat
  hr : 6 ≤ nr
  mr : Nat
  mb : Nat
  rd : Fin mr → Fin nb
  bd : Fin mb → Fin nr
  reds : Fin mr → Run J.R J.B
  blues : Fin mb → Run J.B J.R
  rdFar : ∀ i, J.D ≤ (rd i).val+1
  bdFar : ∀ i, J.D ≤ (bd i).val+1
  rdInc : ∀ i j, i.val < j.val → (rd i).val < (rd j).val
  bdInc : ∀ i j, i.val < j.val → (bd i).val < (bd j).val
  redOrder : ∀ i j, i.val < j.val → (reds j).len ≤ (reds i).len
  blueOrder : ∀ i j, i.val < j.val → (blues j).len ≤ (blues i).len
  redShort : ∀ i, (reds i).len ≤ J.m
  blueShort : ∀ i, (blues i).len ≤ J.m

namespace Routing
variable (S : Routing J)
def layout : Layout S.nr S.nb J.Payload where
  r := J.R
  b := J.B
  redPort i w := ∃ k, S.rd k = i ∧ w = (S.reds k).head
  bluePort i w :=
    (∃ k, S.bd k = i ∧ w = (S.blues k).head) ∨
    (i.val = 2 ∧ w = .c0) ∨ (i.val = 5 ∧ w = J.firstF) ∨ (i.val = 1 ∧ w = J.firstM)

abbrev V := Vertex S.nr S.nb J.Payload

/-- This is a normal form of paths in the real physical graph: no abstract
model of a lane or cycle is used at this point. -/
inductive CoreNormal : Nat → Nat → J.Payload → Prop where
  | redLane (i : Fin S.mr) {x y : Nat} {w : J.Payload} :
      Path J.R J.B (S.reds i).head x y w →
      CoreNormal (x+1) ((S.rd i).val+1+y) w
  | blueLane (i : Fin S.mb) {x y : Nat} {w : J.Payload} :
      Path J.R J.B (S.blues i).head x y w →
      CoreNormal ((S.bd i).val+1+x) (y+1) w
  | clock {x y : Nat} {w : J.Payload} :
      Path J.R J.B .c0 x y w → CoreNormal (3+x) (1+y) w
  | feeder {x y : Nat} {w : J.Payload} :
      Path J.R J.B J.firstF x y w → CoreNormal (6+x) (1+y) w
  | masker {x y : Nat} {w : J.Payload} :
      Path J.R J.B J.firstM x y w → CoreNormal (2+x) (1+y) w

theorem core_iff {x y : Nat} {w : J.Payload} :
    Path S.layout.Red S.layout.Blue .root x y (.core w) ↔ S.CoreNormal x y w := by
  constructor
  · intro h
    have h' := S.layout.normal_of_path h
    cases h' with
    | exitRed i hp p =>
      change ∃ k, S.rd k = i ∧ _ at hp
      obtain ⟨k,rfl,rfl⟩ := hp
      exact .redLane k p
    | exitBlue i hp p =>
      change ((∃ k, S.bd k = i ∧ _) ∨ _) at hp
      rcases hp with ⟨k,rfl,rfl⟩ | ⟨hd,rfl⟩ | ⟨hd,rfl⟩ | ⟨hd,rfl⟩
      · exact .blueLane k p
      · simpa only [hd,Nat.add_comm 1] using CoreNormal.clock (S := S) p
      · simpa only [hd,Nat.add_comm 1] using CoreNormal.feeder (S := S) p
      · simpa only [hd,Nat.add_comm 1] using CoreNormal.masker (S := S) p
  · intro h
    apply S.layout.path_of_normal
    cases h with
    | redLane i p => exact .exitRed (S.rd i) ⟨i,rfl,rfl⟩ p
    | blueLane i p => exact .exitBlue (S.bd i) (Or.inl ⟨i,rfl,rfl⟩) p
    | clock p =>
      have nr := S.hr
      simpa only [Nat.add_comm 1] using (Layout.Normal.exitBlue (L := S.layout)
        ⟨2,by omega⟩ (Or.inr (Or.inl ⟨rfl,rfl⟩)) p)
    | feeder p =>
      have nr := S.hr
      simpa only [Nat.add_comm 1] using (Layout.Normal.exitBlue (L := S.layout)
        ⟨5,by omega⟩ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) p)
    | masker p =>
      have nr := S.hr
      simpa only [Nat.add_comm 1] using (Layout.Normal.exitBlue (L := S.layout)
        ⟨1,by omega⟩ (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) p)

theorem positive_walk_core {x y : Nat} {v : S.V} (hx : 0 < x) (hy : 0 < y)
    (h : Path S.layout.Red S.layout.Blue .root x y v) :
    ∃ w, v = .core w ∧ S.CoreNormal x y w := by
  have h' := S.layout.normal_of_path h
  cases h' with
  | atRoot => omega
  | redAxis => omega
  | blueAxis => omega
  | exitRed i port p => exact ⟨_,rfl,S.core_iff.mp h⟩
  | exitBlue i port p => exact ⟨_,rfl,S.core_iff.mp h⟩

theorem red_lane_excludes {i : Fin S.mr} {t : Nat} (ht : t < (S.reds i).len)
    {x y : Nat} {w : J.Payload} (h : S.CoreNormal x y w)
    (hx : x = t+1) (hy : y = (S.rd i).val+1) :
    w = (S.reds i).item ⟨t,ht⟩ := by
  have hsmall : t+1 ≤ J.m := by have := S.redShort i; omega
  have hfar := S.rdFar i
  cases h with
  | redLane k p =>
    exact (same_color_source S.rd S.reds (fun _ => True) S.rdInc S.redOrder ht trivial
      (by omega) hy p).2
  | blueLane k p =>
    have hk := S.bdFar k
    have hj := J.small_ltD
    omega
  | clock p =>
    have bad := (J.main_excludes_thin_far .c0 (Or.inl ⟨rfl,rfl,rfl⟩) p).1 (by omega)
    omega
  | feeder p =>
    have bad := (J.main_excludes_thin_far J.firstF (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) p).1 (by omega)
    omega
  | masker p =>
    have bad := (J.main_excludes_thin_far J.firstM (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) p).1 (by omega)
    omega

theorem blue_lane_excludes {i : Fin S.mb} {t : Nat} (ht : t < (S.blues i).len)
    {x y : Nat} {w : J.Payload} (h : S.CoreNormal x y w)
    (hx : x = (S.bd i).val+1) (hy : y = t+1) :
    w = (S.blues i).item ⟨t,ht⟩ := by
  have hsmall : t+1 ≤ J.m := by have := S.blueShort i; omega
  have hfar := S.bdFar i
  cases h with
  | blueLane k p =>
    exact (same_color_source S.bd S.blues (fun _ => True) S.bdInc S.blueOrder ht trivial
      (by omega) hx p.flip).2
  | redLane k p =>
    have hk := S.rdFar k
    have hj := J.small_ltD
    omega
  | clock p =>
    have bad := (J.main_excludes_thin_far .c0 (Or.inl ⟨rfl,rfl,rfl⟩) p).2 (by omega)
    omega
  | feeder p =>
    have bad := (J.main_excludes_thin_far J.firstF (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) p).2 (by omega)
    omega
  | masker p =>
    have bad := (J.main_excludes_thin_far J.firstM (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) p).2 (by omega)
    omega

theorem red_lane_isolates (i : Fin S.mr) (t : Nat) (ht : t < (S.reds i).len)
    (v : S.V) :
    Path S.layout.Red S.layout.Blue .root (t+1) ((S.rd i).val+1) v ↔
      v = .core ((S.reds i).item ⟨t,ht⟩) := by
  constructor
  · intro h
    obtain ⟨w,rfl,hw⟩ := S.positive_walk_core (by omega) (by omega) h
    exact congrArg Vertex.core (S.red_lane_excludes ht hw rfl rfl)
  · rintro rfl
    simpa only [Nat.add_zero] using S.core_iff.mpr (.redLane i ((S.reds i).reaches t ht))

theorem blue_lane_isolates (i : Fin S.mb) (t : Nat) (ht : t < (S.blues i).len)
    (v : S.V) :
    Path S.layout.Red S.layout.Blue .root ((S.bd i).val+1) (t+1) v ↔
      v = .core ((S.blues i).item ⟨t,ht⟩) := by
  constructor
  · intro h
    obtain ⟨w,rfl,hw⟩ := S.positive_walk_core (by omega) (by omega) h
    exact congrArg Vertex.core (S.blue_lane_excludes ht hw rfl rfl)
  · rintro rfl
    simpa only [Nat.add_zero] using S.core_iff.mpr (.blueLane i ((S.blues i).reaches t ht).flip)

theorem low_row_eq (j : Nat) {x y : Nat} {w : J.Payload}
    (h : S.CoreNormal x y w) (hx : x = j) (hy : y = 1) (hj : j < J.D) :
    (j = 3 ∧ w = .c0) ∨ (j = 4 ∧ w = .c1) ∨ (j = 2 ∧ w = J.firstM) ∨
    (∃ i : Fin J.A, j = 6+i.val ∧ w = .feed i) := by
  cases h with
  | redLane i p =>
    have hfar := S.rdFar i
    have hh := J.mask_ltD
    omega
  | blueLane i p =>
    have hfar := S.bdFar i
    omega
  | clock p =>
    have hh := J.clock_paths p
    cases w <;> dsimp [clockCoordinates] at hh <;>
      (first | contradiction | (left; exact ⟨by omega,rfl⟩) |
        (right; left; exact ⟨by omega,rfl⟩) | omega)
  | feeder p =>
    have hh := J.feed_paths p
    cases w <;> dsimp [feedCoordinates] at hh <;> try contradiction
    case feed i =>
      obtain ⟨ha,hb⟩ := hh
      exact Or.inr (Or.inr (Or.inr ⟨i,by omega,rfl⟩))
    case flower _ _ =>
      obtain ⟨_,_,_,_,_,_,_,eq⟩ := hh
      omega
  | @masker x y w p =>
    have hb : y = 0 := by omega
    rw [hb] at p
    obtain ⟨rx,rfl⟩ := J.mask_y_zero p
    exact Or.inr (Or.inr (Or.inl ⟨by omega,rfl⟩))

theorem clock0_isolates (v : S.V) :
    Path S.layout.Red S.layout.Blue .root 3 1 v ↔ v = .core .c0 := by
  constructor
  · intro h
    obtain ⟨w,rfl,hw⟩ := S.positive_walk_core (by omega) (by omega) h
    have hl := J.mask_ltD
    rcases S.low_row_eq 3 hw rfl rfl (by omega) with ⟨_,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨i,h,_⟩
    · rfl
    · omega
    · omega
    · omega
  · rintro rfl
    exact S.core_iff.2 (.clock .nil)

theorem clock1_isolates (v : S.V) :
    Path S.layout.Red S.layout.Blue .root 4 1 v ↔ v = .core .c1 := by
  constructor
  · intro h
    obtain ⟨w,rfl,hw⟩ := S.positive_walk_core (by omega) (by omega) h
    have hl := J.mask_ltD
    rcases S.low_row_eq 4 hw rfl rfl (by omega) with ⟨h,_⟩ | ⟨_,rfl⟩ | ⟨h,_⟩ | ⟨i,h,_⟩
    · omega
    · rfl
    · omega
    · omega
  · rintro rfl
    exact S.core_iff.2 (.clock (Path.red Path.nil R.clock))

theorem feed_isolates (i : Fin J.A) (v : S.V) :
    Path S.layout.Red S.layout.Blue .root (6+i.val) 1 v ↔ v = .core (.feed i) := by
  constructor
  · intro h
    obtain ⟨w,rfl,hw⟩ := S.positive_walk_core (by omega) (by omega) h
    have hl := J.expandD
    have hm := J.hAm
    have hi := i.isLt
    rcases S.low_row_eq _ hw rfl rfl (by omega) with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨k,h,rfl⟩
    · omega
    · omega
    · omega
    · have hk : k = i := Fin.ext (by omega)
      subst k
      rfl
  · rintro rfl
    exact S.core_iff.2 (.feeder (J.feed_reaches i))

/-- The paper's diagonal has no private mask competition, even if the
private mask entrance is followed to the physical end of the word. -/
theorem private_mask_avoids_diag (i : Fin (3+2*J.T)) (d x y t : Nat)
    (hd : J.D ≤ d) {v : J.Payload} (p : Path J.R J.B (.mask i) x y v) :
    ¬ ((x+1 = 3+t ∧ d+y = 2+t) ∨ (d+x = 3+t ∧ y+1 = 2+t)) := by
  have hb := J.mask_path_budget p
  have hD := J.mask_ltD
  intro h
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> omega

/-- Translating to actual input coordinates includes the unique red edge. -/
theorem red_lane_input_singleton {C : Nat} (E : Labels J.Payload C)
    (i : Fin S.mr) (t : Nat) (ht : t < (S.reds i).len) :
    let E' := Vertex.labels (nr := S.nr) (nb := S.nb) E
    ILR.IsPoint (ILR.inputSet (graphOf E' S.layout.Red S.layout.Blue)
      (pin (E'.toFin .root)) (t+2) ((S.rd i).val+1))
      (E'.toFin (.core ((S.reds i).item ⟨t,ht⟩))) := by
  exact (pinned_point_iff _ _ _ _ _ _ _).2 (S.red_lane_isolates i t ht)

theorem blue_lane_input_singleton {C : Nat} (E : Labels J.Payload C)
    (i : Fin S.mb) (t : Nat) (ht : t < (S.blues i).len) :
    let E' := Vertex.labels (nr := S.nr) (nb := S.nb) E
    ILR.IsPoint (ILR.inputSet (graphOf E' S.layout.Red S.layout.Blue)
      (pin (E'.toFin .root)) ((S.bd i).val+2) (t+1))
      (E'.toFin (.core ((S.blues i).item ⟨t,ht⟩))) := by
  exact (pinned_point_iff _ _ _ _ _ _ _).2 (S.blue_lane_isolates i t ht)

end Routing
end Design
end ILR.G2Pinned

#print axioms ILR.G2Pinned.Design.Routing.core_iff
#print axioms ILR.G2Pinned.Design.Routing.red_lane_isolates
#print axioms ILR.G2Pinned.Design.Routing.blue_lane_isolates
#print axioms ILR.G2Pinned.Design.Routing.clock0_isolates
#print axioms ILR.G2Pinned.Design.Routing.clock1_isolates
#print axioms ILR.G2Pinned.Design.Routing.feed_isolates
#print axioms ILR.G2Pinned.Design.Routing.private_mask_avoids_diag
#print axioms ILR.G2Pinned.Design.Routing.red_lane_input_singleton
#print axioms ILR.G2Pinned.Design.Routing.blue_lane_input_singleton

