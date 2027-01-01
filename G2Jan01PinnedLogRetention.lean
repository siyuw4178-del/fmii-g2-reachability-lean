
import G2Jan01PinnedChooseGraph
import G2Jan01PinnedGraphClass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace ILR.G2Pinned.Design.PrimeData
variable {J : Design} (E : J.PrimeData)

theorem chosen_product {Y : Nat} (u v : Fin Y) :
    (E.chosenPrime u v).ProdP = ∏ q ∈ E.keep u v, E.p q := by
  classical
  unfold ProdP
  let K := E.chosenSelection u v
  change (∏ j : Fin K.size, E.p (K.old j)) = _
  apply Finset.prod_bij
    (i := fun j (_ : j ∈ Finset.univ) => K.old j)
  · intro j _
    exact Selection.fromFinset_keeps _ j
  · intro j hj j' hj' h
    exact K.injective h
  · intro j hj
    let f := (E.keep u v).equivFin
    exact ⟨f ⟨j,hj⟩,Finset.mem_univ _,by change (f.symm (f ⟨j,hj⟩)).val=j; simp⟩
  · intro j _
    rfl

theorem chosen_log {Y : Nat} (u v : Fin Y) :
    Real.log ((E.chosenPrime u v).ProdP : ℝ) = ∑ q ∈ E.keep u v, Real.log (E.p q) := by
  rw [E.chosen_product u v,Nat.cast_prod]
  exact Real.log_prod _ _ (fun i _ => by exact_mod_cast (E.prime i).ne_zero)

theorem exists_log_retained {Y : Nat} (hY : 0<Y) (hy : ∀ q, E.p q≤Y) :
    ∃ u v : Fin Y,
      (∑ q : Fin J.q, Real.log (E.p q)) -
        Real.log ((E.chosenPrime u v).ProdP : ℝ) ≤
          ∑ q : Fin J.q, (10*((E.phaseSet q).card : ℝ)/E.p q)*Real.log (E.p q) := by
  classical
  obtain ⟨u,v,hl,_,_,_⟩ := E.exists_chosen_graph hY hy
    (fun q => Real.log (E.p q))
    (fun q => Real.log_nonneg (by exact_mod_cast (E.prime q).one_lt.le))
  refine ⟨u,v,?_⟩
  rw [E.chosen_log]
  have full := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin J.q))
    (fun i => i ∈ E.keep u v) (fun i => Real.log (E.p i))
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_filter] at full
  have z : (∑ x ∈ Finset.univ.filter (fun i => i ∈ E.keep u v), Real.log (E.p x)) =
    ∑ x ∈ E.keep u v, Real.log (E.p x) := by simp
  change (∑ q : Fin J.q, Real.log (E.p q)) - ∑ q ∈ E.keep u v, Real.log (E.p q) ≤ _
  linarith

theorem chosen_graph_class {Y : Nat} (u v : Fin Y) :
    let R := E.chosenRouting u v
    let K := E.chosenSelection u v
    (Routing.FilledPacking R.exactGraph (K.size+1)) ∧
    (∀ k, Routing.FilledPacking R.exactGraph k → k≤K.size+1) ∧
    (∃ H : Finset (Fin R.stateSize), H.card=K.size+1 ∧ Routing.Feedback R.exactGraph H) ∧
    (∀ H : Finset (Fin R.stateSize), Routing.Feedback R.exactGraph H → K.size+1 ≤ H.card) ∧
    (∀ x y, Routing.RankOneScc R.exactGraph x → Routing.RankOneScc R.exactGraph y →
      Routing.Reach R.exactGraph x y ∧ Routing.Reach R.exactGraph y x) := by
  intro R K
  exact ⟨R.packed_attained,fun _ => R.packed_upper,R.fvs_attained,fun H => R.feedback_lower H,
    fun x y => R.at_most_one_rank_one_scc (E.chosenPrime u v) x y⟩

end ILR.G2Pinned.Design.PrimeData

#print axioms ILR.G2Pinned.Design.PrimeData.chosen_product
#print axioms ILR.G2Pinned.Design.PrimeData.chosen_log
#print axioms ILR.G2Pinned.Design.PrimeData.exists_log_retained
#print axioms ILR.G2Pinned.Design.PrimeData.chosen_graph_class

