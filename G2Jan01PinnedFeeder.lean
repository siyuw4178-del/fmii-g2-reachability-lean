
import G2Jan01PinnedPhase
import G2Jan01PinnedBudget
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace ILR.G2Pinned.Design
variable {J : Design}
structure PrimeData (J : Design) where
  p : Fin J.q → Nat
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p
  det : ∀ i, J.a i*J.b i=p i+J.r i
  twoR : ∀ i, 2*J.r i ≤ J.b i
  aLt : ∀ i, J.a i < p i
  Amax : ∀ i, J.a i ≤ J.A
  proper : ∀ i, ∃ z : ZMod (p i), ¬ BNode.HasPhase (p i) (J.a i) (J.r i) (J.b i) z
  Tdef : J.T=10*J.m+30
  gate_iff : ∀ (x : Fin J.A) (i : Fin J.q) (v : J.Flower i),
    J.gate x i v ↔ x.val < J.a i ∧
      ¬ BNode.HasPhase (p i) (J.a i) (J.r i) (J.b i)
        (2*(J.a i : ZMod (p i))-3-(weight (p i) (J.a i) (6+x.val) 2-BNode.phase (p i) v))

namespace PrimeData
variable (E : PrimeData J)

def ProdP := ∏ i : Fin J.q, E.p i

theorem positiveP : 0 < E.ProdP := by
  unfold ProdP
  classical
  suffices ∀ s : Finset (Fin J.q), 0 < ∏ i ∈ s, E.p i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact Nat.mul_pos (E.prime i).pos ih

theorem each_dvd_prod (i : Fin J.q) : E.p i ∣ E.ProdP := by
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem all_dvd_prod {t : Nat} (h : ∀ i, E.p i ∣ t) : E.ProdP ∣ t := by
  unfold ProdP
  classical
  suffices ∀ ss : Finset (Fin J.q), (∏ j ∈ ss, E.p j) ∣ t from this _
  intro ss
  induction ss using Finset.induction_on with
  | empty => simp
  | @insert i ss hnot ih =>
    rw [Finset.prod_insert hnot]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h i) ih
    apply (E.prime i).coprime_iff_not_dvd.mpr
    suffices h : ∀ ss : Finset (Fin J.q), i ∉ ss → ¬ E.p i ∣ ∏ j ∈ ss, E.p j from h ss hnot
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (E.prime i).ne_one
    | @insert j s hj ih =>
      intro hnot' hd
      rw [Finset.prod_insert hj, (E.prime i).dvd_mul] at hd
      rcases hd with hprime | hh
      · have hpq : E.p i = E.p j := ((E.prime j).eq_one_or_self_of_dvd _ hprime).resolve_left
          (E.prime i).ne_one
        exact hnot' (E.distinct hpq ▸ Finset.mem_insert_self j s)
      · exact ih (fun hs => hnot' (Finset.mem_insert_of_mem hs)) hh

theorem missing_prime {t : Nat} (h : ¬ E.ProdP ∣ t) : ∃ i, ¬ E.p i ∣ t := by
  classical
  by_contra! a
  exact h (E.all_dvd_prod a)

theorem escape_phase (i : Fin J.q) (t : Nat) (ht : ¬E.p i ∣ t) :
    ∃ v : J.Flower i, ¬ BNode.HasPhase (E.p i) (J.a i) (J.r i) (J.b i)
      (BNode.phase (E.p i) v-((J.a i : ZMod (E.p i))-1)*t) := by
  classical
  letI : Fact (E.p i).Prime := ⟨E.prime i⟩
  let d : ZMod (E.p i) := ((J.a i : ZMod (E.p i))-1)*t
  have ha : 2 ≤ J.a i := J.ha i
  have haq := E.aLt i
  have hzero : ((J.a i : ZMod (E.p i))-1) ≠ 0 := by
    rw [← Nat.cast_one (R := ZMod (E.p i)), ← Nat.cast_sub (by omega)]
    intro h
    have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (J.a i-1) (E.p i)).1 h
    have hh := Nat.le_of_dvd (show 0 < J.a i-1 by omega) hd
    omega
  have hd0 : d ≠ 0 := mul_ne_zero hzero (fun he => ht ((ZMod.natCast_zmod_eq_zero_iff_dvd t _).1 he))
  change ∃ v : J.Flower i, ¬ BNode.HasPhase (E.p i) (J.a i) (J.r i) (J.b i)
    (BNode.phase (E.p i) v-d)
  by_contra! no
  let Has (z : ZMod (E.p i)) := BNode.HasPhase (E.p i) (J.a i) (J.r i) (J.b i) z
  have closed z (h : Has z) : Has (z-d) := by
    obtain ⟨w,rfl⟩ := h
    exact no w
  have all (k : Nat) : Has ((k : ZMod (E.p i))*(-d)) := by
    induction k with
    | zero => simpa [Has] using (show Has 0 from ⟨.hub,rfl⟩)
    | succ k ih =>
      have he : ((k+1 : Nat) : ZMod (E.p i))*(-d) = (k : ZMod (E.p i))*(-d)-d := by
        push_cast
        ring
      simpa only [he] using closed _ ih
  obtain ⟨z,hz⟩ := E.proper i
  let v : ZMod (E.p i) := z/(-d)
  have ex : ((v.val : Nat) : ZMod (E.p i))*(-d)=z := by
    rw [ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ z (neg_ne_zero.mpr hd0)
  exact hz (ex ▸ all v.val)

/-- Smith-index lattice criterion realized by genuine complete cycles,
not a walk in the phase quotient. -/
theorem feeder_candidate (i : Fin J.q) (u : Fin J.A) (e w : J.Flower i) (t : Nat)
    (ht : J.T < t) (gate : J.gate u i e)
    (φ : weight (E.p i) (J.a i) (3+t) (2+t) =
      (weight (E.p i) (J.a i) (6+u.val) 2-BNode.phase (E.p i) e)+BNode.phase (E.p i) w) :
    ∃ x y : Nat, 6+x=3+t ∧ 1+y=2+t ∧ Path J.R J.B J.firstF x y (.flower i w) := by
  obtain ⟨sR,sB,hS,sh⟩ := BNode.suffix_bounded (J.ha i) (J.hr i) (J.hb i) (J.hua i) (J.hvb i) e
  obtain ⟨pR,pB,hP,ph⟩ := BNode.prefix_bounded (J.ha i) (J.hr i) (J.hb i) (J.hua i) (J.hvb i) w
  have pp := BNode.phase_offset (J.hr i) (J.hb i) (E.det i)
    (x := 6+u.val) (y := 2) (sh.join ph)
  have hweights :
      weight (E.p i) (J.a i) (3+t) (2+t) =
        weight (E.p i) (J.a i) (6+u.val+(sR+pR)) (2+(sB+pB)) :=
    φ.trans pp.symm
  have hu := u.isLt
  have hm := J.hAm
  have htime := E.Tdef
  obtain ⟨l,k,hx,hy⟩  := determinant_lift (m := J.m) (E.prime i).pos (J.ha i) (E.twoR i) (E.det i)
    (by omega) (by omega) (by omega) hweights
  have l1 := (BNode.genuine_U_cycle (r := J.r i) (b := J.b i) (J.ha i)).repeat_loop l
  have l2 := (BNode.genuine_V_cycle (a := J.a i) (J.hr i) (J.hb i)).repeat_loop k
  have p := ((sh.join l1).join l2).join ph
  have H := J.load_reaches gate p
  simp only [Nat.one_mul] at H
  exact ⟨_,_,by omega,by omega,H⟩

theorem feeder_present (t : Nat) (ht : J.T < t) (notP : ¬ E.ProdP ∣ t) :
    ∃ (x y : Nat) (w : J.Payload), 6+x=3+t ∧ 1+y=2+t ∧ Path J.R J.B J.firstF x y w := by
  obtain ⟨i,hi⟩ := E.missing_prime notP
  obtain ⟨w,hw⟩ := E.escape_phase i t hi
  letI : NeZero (E.p i) := ⟨(E.prime i).ne_zero⟩
  let ξ : ZMod (E.p i) :=
    2*(J.a i : ZMod (E.p i))-3+((J.a i : ZMod (E.p i))-1)*t-BNode.phase (E.p i) w
  obtain ⟨x,e,hx⟩ := BNode.complete_source_phases
    (a := J.a i) (r := J.r i) (b := J.b i) (by have := J.ha i; omega)
    (J.hr i) (J.hb i) (E.det i) ξ
  let u : Fin J.A := Fin.castLE (E.Amax i) x
  have hu : u.val=x.val := rfl
  have gate : J.gate u i e := by
    refine (E.gate_iff _ _ _).2 ⟨by simpa only [hu] using x.isLt,?_⟩
    have hw' : 2*(J.a i : ZMod (E.p i))-3-
          (weight (E.p i) (J.a i) (6+u.val) 2-BNode.phase (E.p i) e) =
        BNode.phase (E.p i) w-((J.a i : ZMod (E.p i))-1)*t := by
      rw [hu,hx]
      unfold ξ
      ring
    rwa [hw']
  have φ : weight (E.p i) (J.a i) (3+t) (2+t) =
      (weight (E.p i) (J.a i) (6+u.val) 2-BNode.phase (E.p i) e)+BNode.phase (E.p i) w := by
    rw [hu,hx,BNode.diagonal_weight]
    unfold ξ
    ring
  obtain ⟨z,s,hz,hs,hh⟩ := E.feeder_candidate i u e w t ht gate φ
  exact ⟨z,s,_,hz,hs,hh⟩

theorem feeder_absent (x y t : Nat) {w : J.Payload} (hP : E.ProdP ∣ t)
    (hx : 6+x=3+t) (hy : 1+y=2+t) : ¬ Path J.R J.B J.firstF x y w := by
  intro p
  have h := J.feed_paths p
  cases w <;> dsimp [feedCoordinates] at h <;> try contradiction
  case feed i => omega
  case flower i v =>
    obtain ⟨u,e,z,s,g,ph,hz,hs⟩ := h
    have safe := ((E.gate_iff u i e).1 g).2
    have div := (E.each_dvd_prod i).trans hP
    exact BNode.safe_offset_no_diagonal (J.hr i) (J.hb i) (E.det i) div safe
      (by omega) (by omega) ph

end PrimeData
end ILR.G2Pinned.Design

#print axioms ILR.G2Pinned.Design.PrimeData.all_dvd_prod
#print axioms ILR.G2Pinned.Design.PrimeData.escape_phase
#print axioms ILR.G2Pinned.Design.PrimeData.feeder_candidate
#print axioms ILR.G2Pinned.Design.PrimeData.feeder_present
#print axioms ILR.G2Pinned.Design.PrimeData.feeder_absent

