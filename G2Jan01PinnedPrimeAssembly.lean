
import G2Jan01PinnedFeeder
import G2Jan01PinnedPlacement

/-! Finite assembly conditional only on the explicitly stated arithmetic and
selection of safe private ports. The main feeder obligations are discharged. -/
namespace ILR.G2Pinned.Design.Routing
variable {J : Design} (S : J.Routing)

structure SafePrivate (E : PrimeData J) where
  redHead : ∀ i, PrivateHead (S.reds i).head
  blueHead : ∀ i, PrivateHead (S.blues i).head
  redSafe : ∀ (i : Fin S.mr) (j : Fin J.q) (e : J.Flower j),
    (S.reds i).head = .flower j e →
    ¬ BNode.HasPhase (E.p j) (J.a j) (J.r j) (J.b j)
      (2*(J.a j : ZMod (E.p j))-3-
        (weight (E.p j) (J.a j) 1 ((S.rd i).val+1)-BNode.phase (E.p j) e))
  blueSafe : ∀ (i : Fin S.mb) (j : Fin J.q) (e : J.Flower j),
    (S.blues i).head = .flower j e →
    ¬ BNode.HasPhase (E.p j) (J.a j) (J.r j) (J.b j)
      (2*(J.a j : ZMod (E.p j))-3-
        (weight (E.p j) (J.a j) ((S.bd i).val+1) 1-BNode.phase (E.p j) e))

theorem private_flower_no_competition (E : PrimeData J) {i : Fin J.q} {e : J.Flower i}
    {w : J.Payload} {x y u v t : Nat} (div : E.ProdP ∣ t)
    (safe : ¬ BNode.HasPhase (E.p i) (J.a i) (J.r i) (J.b i)
      (2*(J.a i : ZMod (E.p i))-3-
        (weight (E.p i) (J.a i) x y-BNode.phase (E.p i) e)))
    (hx : x+u = 3+t) (hy : y+v = 2+t) :
    ¬ Path J.R J.B (.flower i e) u v w := by
  intro p
  have fn := J.flower_paths p
  cases w <;> try contradiction
  case flower j z =>
    obtain ⟨eq,path⟩ := fn
    subst j
    exact BNode.safe_offset_no_diagonal (J.hr i) (J.hb i) (E.det i)
      ((E.each_dvd_prod i).trans div) safe hx hy path

theorem red_private_no_competition (E : PrimeData J) (C : S.SafePrivate E)
    (i : Fin S.mr) (x y t : Nat) {w} (div : E.ProdP ∣ t)
    (hx : x+1 = 3+t) (hy : (S.rd i).val+1+y = 2+t) :
    ¬ Path J.R J.B (S.reds i).head x y w := by
  intro path
  have hv := C.redHead i
  cases h : (S.reds i).head <;> rw [h] at hv path <;> try contradiction
  case mask j =>
    exact private_mask_avoids_diag j ((S.rd i).val+1) x y t (S.rdFar i) path
      (Or.inl ⟨hx,hy⟩)
  case flower j e =>
    exact private_flower_no_competition E div (C.redSafe i j e h) (by omega) hy path

theorem blue_private_no_competition (E : PrimeData J) (C : S.SafePrivate E)
    (i : Fin S.mb) (x y t : Nat) {w} (div : E.ProdP ∣ t)
    (hx : (S.bd i).val+1+x = 3+t) (hy : y+1 = 2+t) :
    ¬ Path J.R J.B (S.blues i).head x y w := by
  intro path
  have hv := C.blueHead i
  cases h : (S.blues i).head <;> rw [h] at hv path <;> try contradiction
  case mask j =>
    exact private_mask_avoids_diag j ((S.bd i).val+1) x y t (S.bdFar i) path
      (Or.inr ⟨hx,hy⟩)
  case flower j e =>
    exact private_flower_no_competition E div (C.blueSafe i j e h) hx (by omega) path

def residue_conditions (E : PrimeData J) (C : S.SafePrivate E) : S.Conditions E.ProdP where
  positive := E.positiveP
  redHead := C.redHead
  blueHead := C.blueHead
  redSafe := S.red_private_no_competition E C
  blueSafe := S.blue_private_no_competition E C
  feedAbsent := E.feeder_absent
  feedPresent := E.feeder_present

theorem finite_prime_threshold (E : PrimeData J) (C : S.SafePrivate E) (cover : S.Covers)
    (hr : S.nr+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP)
    (hb : S.nb+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP) (N : Nat) :
    ILR.IsReachableIn S.exactGraph S.exactInputs N ↔ 6+2*TargetIndex J.T E.ProdP ≤ N :=
  S.reachability_threshold (S.residue_conditions E C) cover hr hb N

/-- Add k physical red-spine points, with no new exit and no feedback. -/
def extend (k : Nat) : J.Routing where
  nr := S.nr+k
  nb := S.nb
  hr := by have := S.hr; omega
  mr := S.mr
  mb := S.mb
  rd := S.rd
  bd i := Fin.castLE (by omega) (S.bd i)
  reds := S.reds
  blues := S.blues
  rdFar := S.rdFar
  bdFar := S.bdFar
  rdInc := S.rdInc
  bdInc := S.bdInc
  redOrder := S.redOrder
  blueOrder := S.blueOrder
  redShort := S.redShort
  blueShort := S.blueShort

theorem extend_state_size (k : Nat) : (S.extend k).stateSize = S.stateSize+k := by
  unfold stateSize
  change 1+(S.nr+k+(S.nb+J.payloadSize)) = _
  omega

theorem extend_coverage (k : Nat) (h : S.Covers) : (S.extend k).Covers := h
theorem extend_safe (k : Nat) (E : PrimeData J) (C : S.SafePrivate E) :
    (S.extend k).SafePrivate E :=
  ⟨C.redHead,C.blueHead,C.redSafe,C.blueSafe⟩

/-- Same target, same paper budget, same strict one-input graph after padding. -/
theorem finite_prime_same_n (E : PrimeData J) (C : S.SafePrivate E) (hc : S.Covers)
    {n : Nat} (hn : S.stateSize ≤ n) (ht : n+J.m+1 ≤ 6+2*TargetIndex J.T E.ProdP) :
    ∃ R : J.Routing, R.stateSize = n ∧
      ∀ N, ILR.IsReachableIn R.exactGraph R.exactInputs N ↔ 6+2*TargetIndex J.T E.ProdP ≤ N := by
  let R := S.extend (n-S.stateSize)
  have hnR : R.stateSize = n := by
    simp only [R,extend_state_size]
    omega
  have hr : R.nr ≤ n := by have hh := R.state_size_formula; omega
  have hb : R.nb ≤ n := by have hh := R.state_size_formula; omega
  exact ⟨R,hnR,fun N => R.finite_prime_threshold E (S.extend_safe _ E C)
    (S.extend_coverage _ hc) (by omega) (by omega) N⟩

theorem root_index_zero {C : Nat} (L : Labels J.Payload C) :
    (S.physicalRoot L).val = 0 := rfl

end ILR.G2Pinned.Design.Routing

#print axioms ILR.G2Pinned.Design.Routing.private_flower_no_competition
#print axioms ILR.G2Pinned.Design.Routing.red_private_no_competition
#print axioms ILR.G2Pinned.Design.Routing.blue_private_no_competition
#print axioms ILR.G2Pinned.Design.Routing.finite_prime_threshold
#print axioms ILR.G2Pinned.Design.Routing.extend_state_size
#print axioms ILR.G2Pinned.Design.Routing.finite_prime_same_n
#print axioms ILR.G2Pinned.Design.Routing.root_index_zero

