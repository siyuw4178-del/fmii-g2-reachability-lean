import G2Jan01LongClockRankClass
import Mathlib.Data.Nat.Prime.Basic

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
open ILR.G2Jan01
open scoped BigOperators
variable {m : Nat} {S : Spec m} {d pad : Nat}

/-- Exact dimension after adding new clock, shifted feeder and finite masks. -/
theorem paper_cost (S : Spec m) (d pad : Nat) (sh : ∀ k,Shape S k) :
    cost S d pad=2*d+1+2*(d+1)+2+S.A+(∑ k : Fin m,(S.a k+S.b k+S.r k))+pad := by
  simp [cost,sizePetal,G2W2ActualBouquetV21.cost]
  apply Finset.sum_congr rfl
  intro k _
  have b := (sh k).b2
  omega

theorem same_n_cost (h : cost S d 0≤n) :
    cost S d (n-cost S d 0)=n := by
  simp [cost] at h ⊢
  omega

/-- Arithmetic assumptions required by the finite construction follow
from the paper's distinct odd primes and a power-of-two clock. -/
theorem clock_coprime_of_power_of_two (h : d=2^e) (prime : ∀ k,S.q k|>Nat.Prime)
    (odd : ∀ k,S.q k≠2) : ∀ k,d.Coprime (S.q k) := by
  intro k
  rw [h]
  apply Nat.Coprime.pow_left
  apply (Nat.prime_two.coprime_iff_not_dvd).mpr
  intro hdiv
  have h' := (Nat.dvd_prime (prime k)).1 hdiv
  rcases h' with h'|h'
  · omega
  · exact odd k h'.symm

theorem prime_pairwise (prime : ∀ k,(S.q k).Prime) (distinct : Function.Injective S.q) :
    (List.map S.q (List.finRange m)).Pairwise Nat.Coprime := by
  rw [List.pairwise_map]
  apply (List.nodup_finRange m).imp
  intro i j ne
  apply ((prime i).coprime_iff_not_dvd).mpr
  intro hd
  rcases (Nat.dvd_prime (prime j)).mp hd with one|eq
  · exact (prime i).ne_one one
  · exact ne (distinct eq)

/-- This is the original graph and input-support theorem, at exactly n
states; no asymptotic prime supply, implicit recurrence, or weaker model.
The witness for A is stronger than required (at most one cyclic rank-one
SCC in the entire graph). -/
theorem long_clock_same_n (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,(S.q k).gcd (S.a k-1)=1)
    (pair : List.Pairwise Nat.Coprime (List.map S.q (List.finRange m)))
    (cop : ∀ k,d.Coprime (S.q k)) (bud : ClockBudget S) (dT : S.T<d)
    (hfit : cost S d 0≤n) :
    ∃ (c : Nat) (G : Graph n) (U : Inputs n c),
      (∀ N,IsReachableIn G U N ↔ firstIndex S d≤N) ∧
      Packing G (m+1) ∧ (∀ k,Packing G k→k≤m+1) ∧
      (∃ H : Finset (Fin n),H.card=m+1 ∧ Feedback G H) ∧
      (∀ H : Finset (Fin n),Feedback G H→m+1≤H.card) ∧
      (∀ u v,RankOneScc G u→RankOneScc G v→Reach G u v ∧ Reach G v u) := by
  let p := n-cost S d 0
  have e : cost S d p=n := same_n_cost hfit
  have dp : 0<d := by omega
  have allN : ∀ N,IsReachableIn (graph S d p) (inputs S d p) N ↔ firstIndex S d≤N :=
    exact_first_index d2 sh slope pair cop bud dT
  have structural := packing_feedback_exact (S:=S) (pad:=p) dp (fun k=>by have := (sh k).a2;omega)
  have cl := at_most_one_rank_one_scc (S:=S) (pad:=p) dp sh
  suffices h : ∃ (c : Nat) (G : Graph (cost S d p)) (U : Inputs (cost S d p) c),
      (∀ N,IsReachableIn G U N ↔ firstIndex S d≤N) ∧
      Packing G (m+1) ∧ (∀ k,Packing G k→k≤m+1) ∧
      (∃ H : Finset (Fin (cost S d p)),H.card=m+1 ∧ Feedback G H) ∧
      (∀ H : Finset (Fin (cost S d p)),Feedback G H→m+1≤H.card) ∧
      (∀ u v,RankOneScc G u→RankOneScc G v→Reach G u v ∧ Reach G v u) by
    rw [e] at h
    exact h
  exact ⟨_,graph S d p,inputs S d p,allN,structural.1,structural.2.1,structural.2.2.1,structural.2.2.2,cl⟩

theorem odd_prime_long_clock_same_n (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,(S.q k).gcd (S.a k-1)=1)
    (prime : ∀ k,(S.q k).Prime) (odd : ∀ k,S.q k≠2)
    (distinct : Function.Injective S.q) (dyadic : d=2^e)
    (bud : ClockBudget S) (dT : S.T<d)
    (hfit : 2*d+1+2*(d+1)+2+S.A+(∑ k : Fin m,(S.a k+S.b k+S.r k))≤n) :
    ∃ (c : Nat) (G : Graph n) (U : Inputs n c),
      (∀ N,IsReachableIn G U N ↔ firstIndex S d≤N) ∧
      Packing G (m+1) ∧ (∀ k,Packing G k→k≤m+1) ∧
      (∃ H : Finset (Fin n),H.card=m+1 ∧ Feedback G H) ∧
      (∀ H : Finset (Fin n),Feedback G H→m+1≤H.card) ∧
      (∀ u v,RankOneScc G u→RankOneScc G v→Reach G u v ∧ Reach G v u) := by
  apply long_clock_same_n d2 sh slope (prime_pairwise prime distinct)
    (clock_coprime_of_power_of_two dyadic prime odd) bud dT
  rw [paper_cost S d 0 sh]
  simpa using hfit

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.paper_cost
#print axioms ILR.G2Jan01.LongClock.same_n_cost
#print axioms ILR.G2Jan01.LongClock.clock_coprime_of_power_of_two
#print axioms ILR.G2Jan01.LongClock.prime_pairwise
#print axioms ILR.G2Jan01.LongClock.odd_prime_long_clock_same_n

