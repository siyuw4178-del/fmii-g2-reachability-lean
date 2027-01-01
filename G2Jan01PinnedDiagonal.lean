
import G2Jan01PinnedRouting

/-! Finite diagonal assembly: genuine finite input-support conclusions.  The
two number-theoretic feeds and the two private-port avoidance obligations
are explicitly factored out as hypotheses, not axioms. -/
namespace ILR.G2Pinned
namespace Design.Routing
variable {J : Design} (S : J.Routing)

def PrivateHead : J.Payload → Prop
  | .mask _ | .flower _ _ => True
  | _ => False

theorem private_from_target_false {u : J.Payload} (h : PrivateHead u)
    {x y : Nat} (p : Path J.R J.B u x y .target) : False := by
  cases u <;> try contradiction
  case mask i =>
    exact J.mask_paths p
  case flower q e =>
    exact J.flower_paths p

theorem clock_diag_iff {x y t : Nat} {v : J.Payload} (h : Path J.R J.B .c0 x y v)
    (hx : 3+x = 3+t) (hy : 1+y = 2+t) : v = .target := by
  have hh := J.clock_paths h
  cases v <;> dsimp [Design.clockCoordinates] at hh <;> (first | rfl | contradiction | omega)

theorem target_on_diag (t : Nat) :
    Path S.layout.Red S.layout.Blue .root (3+t) (2+t) (.core .target) := by
  have h := S.core_iff.mpr (.clock (J.target_reaches t))
  simpa only [show 1+(t+1)=2+t by omega] using h

theorem first_mask_competes (t : Nat) (ht : t ≤ J.T) :
    ∃ w : J.Payload, w ≠ .target ∧
      Path S.layout.Red S.layout.Blue .root (3+t) (2+t) (.core w) := by
  have h := J.mask_at_diagonal t ht
  refine ⟨.mask ⟨2+2*t,by omega⟩, ?_,?_⟩
  · intro hx
    cases hx
  · simpa only [show 1+(t+1)=2+t by omega,show 2+(t+1)=3+t by omega] using
      S.core_iff.mpr (.masker h)

theorem target_hits_only {x y : Nat}
    (Rhead : ∀ i, PrivateHead (S.reds i).head) (Bhead : ∀ i, PrivateHead (S.blues i).head)
    (p : Path S.layout.Red S.layout.Blue .root x y (.core .target)) :
    ∃ t, x = 3+t ∧ y = 2+t := by
  have hp := S.core_iff.mp p
  cases hp with
  | redLane i h => exact False.elim (private_from_target_false (Rhead i) h)
  | blueLane i h => exact False.elim (private_from_target_false (Bhead i) h)
  | feeder h => exact False.elim (J.feed_paths h)
  | masker h => exact False.elim (J.mask_paths h)
  | @clock x y w h =>
    have hh := J.clock_paths h
    change y=x+1 at hh
    exact ⟨x,rfl,by omega⟩

structure Conditions (P : Nat) where
  positive : 0 < P
  redHead : ∀ i, PrivateHead (S.reds i).head
  blueHead : ∀ i, PrivateHead (S.blues i).head
  redSafe : ∀ (i : Fin S.mr) (x y t : Nat) {w}, P ∣ t →
    x+1 = 3+t → (S.rd i).val+1+y = 2+t → ¬ Path J.R J.B (S.reds i).head x y w
  blueSafe : ∀ (i : Fin S.mb) (x y t : Nat) {w}, P ∣ t →
    (S.bd i).val+1+x = 3+t → y+1 = 2+t → ¬ Path J.R J.B (S.blues i).head x y w
  feedAbsent : ∀ (x y t : Nat) {w}, P ∣ t →
    6+x = 3+t → 1+y = 2+t → ¬ Path J.R J.B J.firstF x y w
  feedPresent : ∀ t, J.T < t → ¬ P ∣ t →
    ∃ (x y : Nat) (w : J.Payload), 6+x = 3+t ∧ 1+y = 2+t ∧ Path J.R J.B J.firstF x y w

theorem diagonal_only_target {P : Nat} (Q : S.Conditions P)
    {x y t : Nat} {w : J.Payload} (p : S.CoreNormal x y w)
    (hx : x = 3+t) (hy : y = 2+t) (late : J.T < t) (hP : P ∣ t) : w = .target := by
  cases p with
  | redLane i h => exact False.elim (Q.redSafe i _ _ t hP hx hy h)
  | blueLane i h => exact False.elim (Q.blueSafe i _ _ t hP hx hy h)
  | clock h => exact clock_diag_iff h hx hy
  | feeder h => exact False.elim (Q.feedAbsent _ _ t hP hx hy h)
  | masker h =>
    have hm := J.mask_path_budget h
    omega

theorem target_diag_iff {P : Nat} (Q : S.Conditions P) (t : Nat) :
    (∀ v, Path S.layout.Red S.layout.Blue .root (3+t) (2+t) v ↔ v = .core .target)
    ↔ J.T < t ∧ P ∣ t := by
  constructor
  · intro h
    have ht : J.T < t := by
      apply Classical.byContradiction
      intro hn
      have hle : t ≤ J.T := by omega
      obtain ⟨w,hnw,hp⟩ := S.first_mask_competes t hle
      have he := (h (.core w)).mp hp
      exact hnw (Vertex.core.inj he)
    refine ⟨ht,?_⟩
    apply Classical.byContradiction
    intro hd
    obtain ⟨x,y,w,hx,hy,hp⟩ := Q.feedPresent t ht hd
    have hv := S.core_iff.mpr (.feeder hp)
    rw [hx,hy] at hv
    have hw := Vertex.core.inj ((h (.core w)).mp hv)
    subst w
    exact J.feed_paths hp
  · rintro ⟨ht,hd⟩ v
    constructor
    · intro hv
      obtain ⟨w,rfl,hp⟩ := S.positive_walk_core (by omega) (by omega) hv
      exact congrArg Vertex.core (S.diagonal_only_target Q hp rfl rfl ht hd)
    · rintro rfl
      exact S.target_on_diag t

def TargetIndex (T P : Nat) := P*(T/P+1)

theorem cutoff_dvd_and_late {P T : Nat} (hp : 0 < P) :
    P ∣ TargetIndex T P ∧ T < TargetIndex T P := by
  constructor
  · exact ⟨T/P+1,rfl⟩
  · unfold TargetIndex
    have h := Nat.mod_add_div T P
    have hl := Nat.mod_lt T hp
    rw [Nat.mul_succ]
    omega

theorem cutoff_minimum {P T t : Nat} (_hp : 0 < P) (late : T < t) (h : P ∣ t) :
    TargetIndex T P ≤ t := by
  obtain ⟨k,rfl⟩ := h
  have hle : T/P < k := by
    apply Classical.byContradiction
    intro hn
    have hk : k ≤ T/P := by omega
    have hm := Nat.mul_le_mul_left P hk
    have hd := Nat.mod_add_div T P
    omega
  exact Nat.mul_le_mul_left P (by omega : T/P+1 ≤ k)

noncomputable def physicalGraph {C : Nat} (E : Labels J.Payload C) :
    ILR.Graph (1+(S.nr+(S.nb+C))) :=
  graphOf (Vertex.labels E) S.layout.Red S.layout.Blue

def physicalRoot {C : Nat} (E : Labels J.Payload C) : Fin (1+(S.nr+(S.nb+C))) :=
  (Vertex.labels E).toFin .root
def physicalTarget {C : Nat} (E : Labels J.Payload C) : Fin (1+(S.nr+(S.nb+C))) :=
  (Vertex.labels E).toFin (.core .target)

def physicalInputs {C : Nat} (E : Labels J.Payload C) : ILR.Inputs (1+(S.nr+(S.nb+C))) 1 :=
  pinnedInputs (S.physicalRoot E)

theorem physical_point_iff {C : Nat} (E : Labels J.Payload C)
    (x y : Nat) (w : S.V) (i : Fin 1) :
    ILR.IsPoint (ILR.inputSet (S.physicalGraph E) (S.physicalInputs E i) (x+1) y)
      ((Vertex.labels E).toFin w) ↔
    (∀ v, Path S.layout.Red S.layout.Blue .root x y v ↔ v = w) :=
  pinned_point_iff (Vertex.labels E) S.layout.Red S.layout.Blue .root x y w

/-- Exact earliest singleton target cell in the actual single-input graph,
given the explicitly separated residue-sieve and saturation obligations. -/
theorem target_point_iff {C P : Nat} (E : Labels J.Payload C) (Q : S.Conditions P)
    (x y : Nat) (i : Fin 1) :
    ILR.IsPoint (ILR.inputSet (S.physicalGraph E) (S.physicalInputs E i) x y)
      (S.physicalTarget E) ↔ ∃ t, J.T < t ∧ P ∣ t ∧ x = 4+t ∧ y = 2+t := by
  cases x with
  | zero =>
    constructor
    · intro h
      have ht := h.hit
      have hn := pinned_no_red (Vertex.labels E) S.layout.Red S.layout.Blue .root y (S.physicalTarget E)
      change _ = true at ht
      rw [show ILR.inputSet (S.physicalGraph E) (S.physicalInputs E i) 0 y (S.physicalTarget E) = false from hn] at ht
      cases ht
    · rintro ⟨t,_,_,hx,_⟩
      omega
  | succ x =>
    rw [show S.physicalTarget E = (Vertex.labels E).toFin (.core .target) from rfl,
      S.physical_point_iff E]
    constructor
    · intro hp
      obtain ⟨t,hx,hy⟩ := S.target_hits_only Q.redHead Q.blueHead ((hp (.core .target)).mpr rfl)
      subst x
      subst y
      obtain ⟨ht,hd⟩ := (S.target_diag_iff Q t).mp hp
      exact ⟨t,ht,hd,by omega,rfl⟩
    · rintro ⟨t,ht,hd,hx,hy⟩
      have ex : x = 3+t := by omega
      subst x
      subst y
      exact (S.target_diag_iff Q t).mpr ⟨ht,hd⟩

theorem exact_target_horizon {C P : Nat} (E : Labels J.Payload C) (Q : S.Conditions P)
    (N : Nat) :
    (∃ x y : Nat, x+y ≤ N ∧ ILR.IsPoint
      (ILR.inputSet (S.physicalGraph E) (S.physicalInputs E 0) x y)
      (S.physicalTarget E)) ↔ 6+2*TargetIndex J.T P ≤ N := by
  constructor
  · rintro ⟨x,y,hN,hp⟩
    obtain ⟨t,ht,hd,rfl,rfl⟩ := (S.target_point_iff E Q x y 0).mp hp
    have hmin := cutoff_minimum Q.positive ht hd
    omega
  · intro hN
    have h := cutoff_dvd_and_late (T := J.T) Q.positive
    exact ⟨4+TargetIndex J.T P,2+TargetIndex J.T P,by omega,
      (S.target_point_iff E Q _ _ 0).mpr ⟨_,h.2,h.1,rfl,rfl⟩⟩

end Design.Routing
end ILR.G2Pinned

#print axioms ILR.G2Pinned.Design.Routing.target_on_diag
#print axioms ILR.G2Pinned.Design.Routing.first_mask_competes
#print axioms ILR.G2Pinned.Design.Routing.target_hits_only
#print axioms ILR.G2Pinned.Design.Routing.target_diag_iff
#print axioms ILR.G2Pinned.Design.Routing.cutoff_minimum
#print axioms ILR.G2Pinned.Design.Routing.target_point_iff
#print axioms ILR.G2Pinned.Design.Routing.exact_target_horizon

