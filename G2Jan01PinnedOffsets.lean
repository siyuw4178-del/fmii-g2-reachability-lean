
import G2Jan01PinnedPrimeAssembly
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace ILR.G2Pinned.Offsets

def affineBad [NeZero q] (Y : Nat) (a d : ZMod q) (S : Finset (ZMod q)) : Finset (Fin Y) :=
  Finset.univ.filter (fun j : Fin Y => a*(j.val : ZMod q)+d ∈ S)

/-- Unconditional finite estimate: a nonzero affine function over a prime
modulus has at most ceil(Y/q) preimages per allowed residue. -/
theorem affineBad_card_ceil {q Y : Nat} [Fact q.Prime] (a d : ZMod q) (ha : a ≠ 0)
    (S : Finset (ZMod q)) (hq : 0 < q) :
    (affineBad Y a d S).card ≤ ((Y+q-1)/q)*S.card := by
  classical
  let c := (Y+q-1)/q
  let Bad := ↥(affineBad Y a d S)
  have bound (i : Bad) : i.val.val/q < c := by
    have hi := i.val.isLt
    change i.val.val/q < (Y+q-1)/q
    have hh := Nat.div_add_mod (Y+q-1) q
    have hm := Nat.mod_lt (Y+q-1) hq
    apply (Nat.div_lt_iff_lt_mul hq).2
    rw [Nat.mul_comm]
    omega
  let F (i : Bad) : Fin c × ↥S :=
    (⟨i.val.val/q,bound i⟩,⟨a*(i.val.val : ZMod q)+d,(Finset.mem_filter.mp i.property).2⟩)
  have inj : Function.Injective F := by
    intro i j e
    apply Subtype.ext
    apply Fin.ext
    have e₁ := congrArg (fun y : Fin c × ↥S => y.1.val) e
    have e₂ := congrArg (fun y : Fin c × ↥S => y.2.val) e
    change i.val.val/q = j.val.val/q at e₁
    change a*(i.val.val : ZMod q)+d=a*(j.val.val : ZMod q)+d at e₂
    have iz := mul_left_cancel₀ ha (add_right_cancel e₂)
    have hz := congrArg ZMod.val iz
    simp only [ZMod.val_natCast] at hz
    have hi := Nat.mod_add_div i.val.val q
    have hj := Nat.mod_add_div j.val.val q
    rw [e₁] at hi
    omega
  have h := Fintype.card_le_of_injective F inj
  change Fintype.card ↥(affineBad Y a d S) ≤ Fintype.card (Fin c × ↥S) at h
  simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,c] using h

theorem affineBad_card_times {q Y : Nat} [Fact q.Prime] (a d : ZMod q) (ha : a ≠ 0)
    (S : Finset (ZMod q)) (hq : 0<q) (hqY : q ≤ Y) :
    q*(affineBad Y a d S).card ≤ 2*Y*S.card := by
  have h := Nat.mul_le_mul_left q (affineBad_card_ceil (Y := Y) a d ha S hq)
  have hp : q*((Y+q-1)/q) ≤ 2*Y := by
    have hh := Nat.mod_add_div (Y+q-1) q
    omega
  have hp' := Nat.mul_le_mul_right S.card hp
  exact h.trans (by simpa only [← Nat.mul_assoc] using hp')

/-- Abstract finite weighted selection, with the two offsets genuinely
chosen once and held in common across all bouquets. -/
theorem exists_small_loss {I T : Type} [Fintype I] [Fintype T] [Nonempty T] [DecidableEq T]
    (bad : I → Finset T) (w : I → ℝ) :
    ∃ t : T, (Fintype.card T : ℝ)*(∑ i : I, if t ∈ bad i then w i else 0) ≤
      ∑ i : I, (bad i).card*w i := by
  classical
  let loss (t : T) := ∑ i : I, if t ∈ bad i then w i else 0
  obtain ⟨t,_,hmin⟩ := Finset.exists_min_image Finset.univ loss Finset.univ_nonempty
  refine ⟨t,?_⟩
  have h : (∑ _ : T, loss t) ≤ ∑ s : T, loss s :=
    Finset.sum_le_sum (fun s _ => hmin s (Finset.mem_univ _))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  unfold loss at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at h
  simpa only [← Finset.sum_filter] using h


def oneBadPair {q : Nat} [NeZero q] (Y : Nat) (redSide : Bool) (a d : ZMod q)
    (S : Finset (ZMod q)) : Finset (Fin Y × Fin Y) :=
  if redSide then (affineBad Y a d S).product Finset.univ
  else Finset.univ.product (affineBad Y a d S)

theorem oneBadPair_card {q Y : Nat} [Fact q.Prime] (redSide : Bool) (a d : ZMod q)
    (ha : a ≠ 0) (S : Finset (ZMod q)) (hq : 0<q) (hqY : q ≤ Y) :
    q*(oneBadPair Y redSide a d S).card ≤ 2*Y*Y*S.card := by
  have h := affineBad_card_times (Y := Y) a d ha S hq hqY
  have h0 := Nat.mul_le_mul_left Y h
  have e1 : q*(Y*(affineBad Y a d S).card) = Y*(q*(affineBad Y a d S).card) := by ring
  have e2 : q*((affineBad Y a d S).card*Y) = Y*(q*(affineBad Y a d S).card) := by ring
  have e3 : Y*(2*Y*S.card) = 2*Y*Y*S.card := by ring
  cases redSide <;> simp [oneBadPair,Finset.card_product,e1,e2,← e3] <;> exact h0

def badPairUnion {q Y k : Nat} [NeZero q] (side : Fin k → Bool)
    (a d : Fin k → ZMod q) (S : Finset (ZMod q)) : Finset (Fin Y × Fin Y) :=
  Finset.univ.biUnion (fun i : Fin k => oneBadPair Y (side i) (a i) (d i) S)

/-- Union bound for all real ports, each attached to one common shift.
No independence assumptions are needed. -/
theorem badPairUnion_card {q Y k : Nat} [Fact q.Prime] (hk : k ≤ 5) (side : Fin k → Bool)
    (a d : Fin k → ZMod q) (ha : ∀ i, a i ≠ 0)
    (S : Finset (ZMod q)) (hq : 0<q) (hqY : q ≤ Y) :
    q*(badPairUnion (Y := Y) side a d S).card ≤ 10*Y*Y*S.card := by
  have h := Nat.mul_le_mul_left q (Finset.card_biUnion_le
    (s := Finset.univ) (t := fun i : Fin k => oneBadPair Y (side i) (a i) (d i) S))
  rw [Finset.mul_sum] at h
  have h2 : (∑ i : Fin k, q*(oneBadPair Y (side i) (a i) (d i) S).card) ≤
      ∑ _ : Fin k, 2*Y*Y*S.card :=
    Finset.sum_le_sum (fun i _ => oneBadPair_card (side i) _ _ (ha i) S hq hqY)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  refine h.trans (h2.trans ?_)
  calc
    k*(2*Y*Y*S.card) ≤ 5*(2*Y*Y*S.card) := Nat.mul_le_mul_right _ hk
    _ = 10*Y*Y*S.card := by ring

/-- The paper's ten-factor bound for a single deterministic common pair.
This lemma is quantitative, not only an existence of a minimizer. -/
theorem weighted_selection {I : Type} [Fintype I] {Y : Nat} (hY : 0 < Y)
    (bad : I → Finset (Fin Y × Fin Y)) (q c : I → Nat) (w : I → ℝ)
    (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i)
    (hcount : ∀ i, q i*(bad i).card ≤ 10*Y*Y*c i) :
    ∃ (u v : Fin Y),
      (∑ i : I, if (u,v) ∈ bad i then w i else 0) ≤ ∑ i : I, (10*(c i : ℝ)/q i)*w i := by
  letI : Nonempty (Fin Y × Fin Y) := ⟨⟨0,hY⟩,⟨0,hY⟩⟩
  obtain ⟨⟨u,v⟩,hmin⟩ := exists_small_loss bad w
  have hY' : 0 < (Y : ℝ) := by exact_mod_cast hY
  let f (i : I) : ℝ := (10*(c i : ℝ)/q i)*w i
  have hc (i : I) : ((bad i).card : ℝ)*w i ≤ (Y : ℝ)*(Y : ℝ)*f i := by
    have hq' : 0 < (q i : ℝ) := by exact_mod_cast hp i
    have h' : (q i : ℝ)*((bad i).card : ℝ) ≤ 10*(Y : ℝ)*(Y : ℝ)*(c i : ℝ) := by
      exact_mod_cast hcount i
    have ht : ((bad i).card : ℝ) ≤ (Y : ℝ)*(Y : ℝ)*(10*(c i : ℝ)/q i) := by
      apply le_of_mul_le_mul_right _ hq'
      calc
        ((bad i).card : ℝ)*(q i : ℝ) ≤ 10*(Y : ℝ)*(Y : ℝ)*(c i : ℝ) := by simpa [mul_comm (q i : ℝ)] using h'
        _ = ((Y : ℝ)*(Y : ℝ)*(10*(c i : ℝ)/q i))*(q i : ℝ) := by
          field_simp
          ring
    simpa [f,mul_assoc] using mul_le_mul_of_nonneg_right ht (hn i)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hmin
  have h2 := hmin.trans (Finset.sum_le_sum (fun i _ => hc i))
  rw [← Finset.mul_sum] at h2
  exact ⟨u,v,le_of_mul_le_mul_left h2 (mul_pos hY' hY')⟩

end ILR.G2Pinned.Offsets

#print axioms ILR.G2Pinned.Offsets.affineBad_card_ceil
#print axioms ILR.G2Pinned.Offsets.affineBad_card_times
#print axioms ILR.G2Pinned.Offsets.exists_small_loss

#print axioms ILR.G2Pinned.Offsets.badPairUnion_card
#print axioms ILR.G2Pinned.Offsets.weighted_selection

