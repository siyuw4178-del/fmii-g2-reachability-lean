import G2Jan01W1CanonicalBank
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin

namespace ILR.G2Jan01.W1
open Fiber
variable {n : Nat} {G : Graph n} {u : Fiber.G}

noncomputable def weightedSizes (L : List (Bill G u)) : List Nat :=
    L.flatMap (fun B=>List.replicate B.weight B.size)

theorem weightedSizes_length (L : List (Bill G u)) :
    (weightedSizes L).length=exponentBilling L := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    simp only [weightedSizes,List.flatMap_cons,List.length_append,List.length_replicate,
      exponentBilling,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem weightedSizes_prod (L : List (Bill G u)) :
    (weightedSizes L).prod=costBilling L := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    simp only [weightedSizes,List.flatMap_cons,List.prod_append,List.prod_replicate,
      costBilling,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    rfl

theorem weightedSizes_sum (L : List (Bill G u)) :
    (weightedSizes L).sum≤2*stateBilling L := by
  induction L with
  | nil => simp [weightedSizes,stateBilling]
  | cons B L ih =>
    have b := Nat.mul_le_mul_right B.size B.weight_bounds.2
    simp only [weightedSizes,List.flatMap_cons,List.sum_append,List.sum_replicate,
      stateBilling,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.mul_add]
    exact Nat.add_le_add b ih

theorem list_AMGM_nat (xs : List Nat) (pos : 0<xs.length) :
    (xs.prod:ℝ)≤((xs.sum:ℝ)/(xs.length:ℝ))^xs.length := by
  classical
  let ys : List ℝ := xs.map Nat.cast
  let z : Fin ys.length→ℝ := ys.get
  let w : Fin ys.length→ℝ := fun _=>1
  have hp : (0:ℝ)<(xs.length:ℝ) := Nat.cast_pos.mpr pos
  have esum : (∑ i : Fin ys.length, w i) = (xs.length:ℝ) := by simp [w,ys]
  have zs : ∀ i,0≤z i := by
    intro i
    simp only [z,List.get_eq_getElem,ys,List.getElem_map]
    exact Nat.cast_nonneg _
  have h := Real.geom_mean_le_arith_mean Finset.univ w z
    (fun _ _=>by simp [w]) (by rw [esum]; exact hp) (fun i _=>zs i)
  have pEq : (∏ i : Fin ys.length, z i)=(xs.prod:ℝ) := by
    rw [← List.prod_ofFn]
    change (List.ofFn ys.get).prod=(xs.prod:ℝ)
    rw [List.ofFn_get,Nat.cast_list_prod]
  have sEq : (∑ i : Fin ys.length, z i)=(xs.sum:ℝ) := by
    rw [← List.sum_ofFn]
    change (List.ofFn ys.get).sum=(xs.sum:ℝ)
    rw [List.ofFn_get,Nat.cast_list_sum]
  simp only [esum,w,one_mul,Real.rpow_one,pEq,sEq] at h
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h (Nat.cast_nonneg xs.length)
  rw [← Real.rpow_mul (Nat.cast_nonneg xs.prod),inv_mul_cancel₀ hp.ne',Real.rpow_one,
    Real.rpow_natCast] at h'
  exact h'

/-- Uniform principal bank bound with actual charged degree d. This
formalizes the weighted AM-GM step of W1 §2, not an artificial
independent assignment of each factor a full n-state budget. -/
theorem canonical_direction_AMGM (G : Graph n) (u : Fiber.G) (k : Nat)
    (up : Primitive u) (pack : PackingBound G k) (real : ∃ z,EligibleZero G u z) :
    let L := canonicalBank G u
    let d := exponentBilling L
    let t := directionBank L
    0<d ∧ d+1≤2*k ∧ ((t*dirLen u:Nat):ℝ)≤((2*(n:ℝ))/(d:ℝ))^d := by
  let L := canonicalBank G u
  let d := exponentBilling L
  let t := directionBank L
  have h := canonical_direction_account G u k up pack real
  have dp : 0<d := h.2.2.1
  have bp : t*dirLen u≤costBilling L := h.2.2.2.2.2.1
  have weighted := weightedSizes_sum L
  have le : (weightedSizes L).sum≤2*n := weighted.trans (Nat.mul_le_mul_left _ h.2.1)
  have hl : (weightedSizes L).length=d := weightedSizes_length L
  have am := list_AMGM_nat (weightedSizes L) (by rw [hl]; exact dp)
  rw [weightedSizes_prod,hl] at am
  have leR : ((weightedSizes L).sum:ℝ)≤2*(n:ℝ) := by
    have h' : ((weightedSizes L).sum:ℝ)≤((2*n:Nat):ℝ) := Nat.cast_le.mpr le
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h'
  have nonneg : (0:ℝ)≤((weightedSizes L).sum:ℝ)/(d:ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd : (0:ℝ)<(d:ℝ) := Nat.cast_pos.mpr dp
  have monotone := pow_le_pow_left₀ nonneg (div_le_div_of_nonneg_right leR hd.le) d
  exact ⟨dp,h.2.2.2.1,(Nat.cast_le.mpr bp).trans (am.trans monotone)⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.list_AMGM_nat
#print axioms ILR.G2Jan01.W1.canonical_direction_AMGM
