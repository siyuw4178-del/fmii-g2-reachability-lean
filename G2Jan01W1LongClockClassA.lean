import G2Jan01W1FinalModel
import G2Jan01LongClockSameN

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton ILR.G2W2SharedV22
open scoped BigOperators
variable {n : Nat} {G : Graph n}

theorem trace_as_walk {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) :
    Walk G (single x) (redCount p) (blueCount p) y := by
  simpa using tr.to_last_edge_walk (Walk.start (U:=single x) (by simp [single]))

theorem reach_iff_longclock (x y : Fin n) :
    Reaches G x y ↔ LongClock.Reach G x y := by
  constructor
  · rintro ⟨p,tr⟩
    exact ⟨_,_,trace_as_walk tr⟩
  · rintro ⟨i,j,w⟩
    obtain ⟨u,p,h,tr,_,_⟩ := Walk.exists_trace w
    have e : u=x := by simpa [single] using h
    subst u
    exact ⟨p,tr⟩

theorem same_iff_longclock (x y : Fin n) :
    SameSCC G x y ↔ LongClock.Reach G x y ∧ LongClock.Reach G y x :=
  and_congr (reach_iff_longclock x y) (reach_iff_longclock y x)

theorem cycleAt_root {x : Fin n} {C : Circle G} (h : CycleAt G x C) :
    SameSCC G x C.root :=
  (component_mem _ _).1 (h _ (Trace.end_in_dest C.simple.2.1 C.simple.1))

theorem cyclic_longclock {x : Fin n} (cyc : Cyclic G x) : LongClock.cyclic G x := by
  obtain ⟨C,hC⟩ := cyc
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := cycleAt_root hC
  have t := hp.append (C.simple.2.1.append hq)
  have nz : 0<(p++(C.trace++q)).length := by simp; have := C.simple.1; omega
  exact ⟨redCount _,blueCount _,by rw [counts_length]; exact nz,trace_as_walk t⟩

theorem closed_inside_component {v : Fin n} {p : List (Step n)} (tr : Trace G v p v) :
    InRegion (component G v) v p := by
  intro z hz
  apply (component_mem _ _).2
  rcases List.mem_cons.mp hz with rfl|hz
  · exact same_refl _
  · obtain ⟨_,_,_,_,a,b⟩ := tr.split_at_destination hz
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩

theorem circle_list_parallel {a : Fiber.G} (cs : List (Circle G))
    (h : ∀ C∈cs,detN a (circleVector C.trace)=0) :
    detN a (rSum cs,bSum cs)=0 := by
  induction cs with
  | nil => simp [rSum,bSum,detN,height,inc]
  | cons C rest ih =>
    have e := h C (by simp)
    have f := ih (fun D hd=>h D (List.mem_cons_of_mem _ hd))
    simp only [detN,height,inc,circleVector,rSum,bSum] at e f
    simp only [rSum,bSum,List.map_cons,List.sum_cons,detN,height,inc,Int.ofNat_add]
    ring_nf at e f ⊢
    omega

theorem closed_parallel {x v : Fin n} {p : List (Step n)} (same : SameSCC G x v)
    (tr : Trace G v p v) {C : Circle G} (hc : CycleAt G x C) (rank : ¬RankTwo G x) :
    detN (circleVector C.trace) (circleVector p)=0 := by
  obtain ⟨D⟩ := decompose tr
  have reg := (base_region D (component G v) (closed_inside_component tr)).2.2
  have h := circle_list_parallel D.circles
    (fun Z hz=>rankOne_parallel rank C Z hc ((cycleAt_same same Z).2 (reg Z hz)))
  have empty : D.base=[] := List.length_eq_zero_iff.mp (closed_base_zero D)
  have r := D.exactRed
  have b := D.exactBlue
  simp only [empty,redCount,blueCount,Nat.zero_add] at r b
  simpa [circleVector,r,b] using h

theorem parallel_pair_from_anchor (c p q : Fiber.G) (pos : 0<dirLen c)
    (hp : detN c p=0) (hq : detN c q=0) : p.1*q.2=p.2*q.1 := by
  have ep : c.1*p.2=c.2*p.1 := by
    have : (c.1:Int)*(p.2:Int)=(c.2:Int)*(p.1:Int) := by
      simp only [detN,height,inc] at hp
      omega
    exact_mod_cast this
  have eq : c.1*q.2=c.2*q.1 := by
    have : (c.1:Int)*(q.2:Int)=(c.2:Int)*(q.1:Int) := by
      simp only [detN,height,inc] at hq
      omega
    exact_mod_cast this
  by_cases c1 : 0<c.1
  · apply Nat.eq_of_mul_eq_mul_left c1
    calc
      c.1*(p.1*q.2)=p.1*(c.1*q.2) := by ring
      _=p.1*(c.2*q.1) := by rw [eq]
      _=q.1*(c.2*p.1) := by ring
      _=q.1*(c.1*p.2) := by rw [ep]
      _=c.1*(p.2*q.1) := by ring
  · have c0 : c.1=0 := by omega
    have cp : 0<c.2 := by unfold dirLen at pos; omega
    rw [c0,Nat.zero_mul] at ep eq
    have p0 : p.1=0 := by
      rcases Nat.mul_eq_zero.mp ep.symm with z|z
      · omega
      · exact z
    have q0 : q.1=0 := by
      rcases Nat.mul_eq_zero.mp eq.symm with z|z
      · omega
      · exact z
    simp [p0,q0]

/-- Long-clock and W1 upper share the literal original graph and the exact
rank-one closed-walk meaning; actual simple cycles suffice for this implication. -/
theorem rankOne_closed_walk {x : Fin n} (cyc : Cyclic G x) (rank : ¬RankTwo G x) :
    LongClock.RankOneScc G x := by
  obtain ⟨C,hC⟩ := cyc
  refine ⟨cyclic_longclock ⟨C,hC⟩,?_⟩
  intro v xv vx a b e f wa wb
  have same := (same_iff_longclock x v).2 ⟨xv,vx⟩
  obtain ⟨u,p,hu,hp,pa,pb⟩ := Walk.exists_trace wa
  obtain ⟨w,q,hw,hq,qa,qb⟩ := Walk.exists_trace wb
  have eu : u=v := by simpa [single] using hu
  have ew : w=v := by simpa [single] using hw
  subst u
  subst w
  have h := parallel_pair_from_anchor (circleVector C.trace) (circleVector p) (circleVector q)
    (positive_cycle_len C.simple) (closed_parallel same hp hC rank) (closed_parallel same hq hC rank)
  simpa [circleVector,pa,pb,qa,qb,Nat.mul_comm] using h

theorem same_rank_one_implies_classA
    (unique : ∀ x y,LongClock.RankOneScc G x→LongClock.RankOneScc G y→
      LongClock.Reach G x y ∧ LongClock.Reach G y x) : ClassA G := by
  intro x y p tr distinct rx ry _ C D hc hd
  exact False.elim (distinct ((same_iff_longclock x y).2
    (unique x y (rankOne_closed_walk ⟨C,hc⟩ rx) (rankOne_closed_walk ⟨D,hd⟩ ry))))

/-- Exact finite lower construction in the *same* ClassA predicate used by
the upper. All dimension, packing/FVS, and original first-index guarantees
are retained verbatim; arithmetic prime supply remains explicit. -/
theorem odd_prime_long_clock_shared_classA {m d e : Nat} {S : Spec m}
    (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,(S.q k).gcd (S.a k-1)=1)
    (prime : ∀ k,(S.q k).Prime) (odd : ∀ k,S.q k≠2)
    (distinct : Function.Injective S.q) (dyadic : d=2^e)
    (bud : ClockBudget S) (dT : S.T<d)
    (hfit : 2*d+1+2*(d+1)+2+S.A+(∑ k : Fin m,(S.a k+S.b k+S.r k))≤n) :
    ∃ (c : Nat) (G : Graph n) (U : Inputs n c),
      (∀ N,IsReachableIn G U N ↔ LongClock.firstIndex S d≤N) ∧
      LongClock.Packing G (m+1) ∧ (∀ k,LongClock.Packing G k→k≤m+1) ∧
      (∃ H : Finset (Fin n),H.card=m+1 ∧ LongClock.Feedback G H) ∧
      (∀ H : Finset (Fin n),LongClock.Feedback G H→m+1≤H.card) ∧
      ClassA G := by
  obtain ⟨c,G,U,h,pack,hpack,fb,hfb,rank⟩ :=
    LongClock.odd_prime_long_clock_same_n d2 sh slope prime odd distinct dyadic bud dT hfit
  exact ⟨c,G,U,h,pack,hpack,fb,hfb,same_rank_one_implies_classA rank⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.rankOne_closed_walk
#print axioms ILR.G2Jan01.W1.same_rank_one_implies_classA
#print axioms ILR.G2Jan01.W1.odd_prime_long_clock_shared_classA

