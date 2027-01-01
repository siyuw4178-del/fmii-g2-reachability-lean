import G2Jan01W1LongClockClassA

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton ILR.G2W2SharedV22
open scoped BigOperators
variable {n : Nat} {G : Graph n}

theorem longclock_packing_list {k : Nat} (p : LongClock.Packing G k) :
    ∃ cs : List (Circle G),cs.length=k ∧ cs.Pairwise (fun C D=>¬Adj C D) := by
  obtain ⟨f,h⟩ := p
  let g (i : Fin k) : Circle G := ⟨(f i).start,(f i).steps,(f i).simple⟩
  let cs := (List.finRange k).map g
  refine ⟨cs,by simp [cs],?_⟩
  unfold cs
  apply List.pairwise_map.mpr
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp only [List.getElem_finRange]
  rintro ⟨z,hz,hz'⟩
  have ne : (⟨i,by simpa using hi⟩ : Fin k) ≠ ⟨j,by simpa using hj⟩ := by
    intro e
    have eq := congrArg Fin.val e
    change i=j at eq
    omega
  exact h _ _ ne z hz hz'

theorem list_packing_longclock (cs : List (Circle G))
    (pair : cs.Pairwise (fun C D=>¬Adj C D)) :
    LongClock.Packing G cs.length := by
  let f (i : Fin cs.length) : LongClock.Cycle G :=
    ⟨(cs.get i).root,(cs.get i).trace,(cs.get i).simple⟩
  refine ⟨f,?_⟩
  intro i j ne z zi zj
  have ne' : i.val≠j.val := fun h=>ne (Fin.ext h)
  rcases lt_or_gt_of_ne ne' with lt|gt
  · exact (List.pairwise_iff_getElem.mp pair) i.val j.val i.isLt j.isLt lt ⟨z,zi,zj⟩
  · exact (List.pairwise_iff_getElem.mp pair) j.val i.val j.isLt i.isLt gt ⟨z,zj,zi⟩

theorem packing_bound_iff_family (k : Nat) : PackingBound G k ↔
    ∀ j,LongClock.Packing G j→j≤k := by
  constructor
  · intro B j p
    obtain ⟨cs,eq,disj⟩ := longclock_packing_list p
    simpa [eq] using B cs disj
  · intro B cs disj
    exact B _ (list_packing_longclock cs disj)

theorem feedback_bound_iff_family (k : Nat) :
    FeedbackBound G k ↔ ∃ H : Finset (Fin n),H.card≤k ∧ LongClock.Feedback G H := Iff.rfl

/-- The lower family, the upper family, and both structural parameters
now use literally the same original ClassA / PackingBound / FeedbackBound
predicates, so the exact finite theorem can be plugged into the upper. -/
theorem odd_prime_long_clock_shared_parameters {m d e : Nat} {S : Spec m}
    (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,(S.q k).gcd (S.a k-1)=1)
    (prime : ∀ k,(S.q k).Prime) (odd : ∀ k,S.q k≠2)
    (distinct : Function.Injective S.q) (dyadic : d=2^e)
    (bud : ClockBudget S) (dT : S.T<d)
    (hfit : 2*d+1+2*(d+1)+2+S.A+(∑ k : Fin m,(S.a k+S.b k+S.r k))≤n) :
    ∃ (c : Nat) (G : Graph n) (U : Inputs n c),
      (∀ N,IsReachableIn G U N ↔ LongClock.firstIndex S d≤N) ∧
      ClassA G ∧
      PackingBound G (m+1) ∧ (∀ k,PackingBound G k→m+1≤k) ∧
      FeedbackBound G (m+1) ∧ (∀ k,FeedbackBound G k→m+1≤k) := by
  obtain ⟨c,G,U,idx,pack,packUp,fb,fbMin,A⟩ :=
    odd_prime_long_clock_shared_classA d2 sh slope prime odd distinct dyadic bud dT hfit
  refine ⟨c,G,U,idx,A,(packing_bound_iff_family _).2 packUp,?_,?_,?_⟩
  · intro k pb
    exact (packing_bound_iff_family k).1 pb _ pack
  · obtain ⟨H,size,h⟩ := fb
    exact (feedback_bound_iff_family _).2 ⟨H,size.le,h⟩
  · intro k f
    obtain ⟨H,le,h⟩ := (feedback_bound_iff_family _).1 f
    exact (fbMin H h).trans le

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.packing_bound_iff_family
#print axioms ILR.G2Jan01.W1.feedback_bound_iff_family
#print axioms ILR.G2Jan01.W1.odd_prime_long_clock_shared_parameters

