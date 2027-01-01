import G2Jan01W1DeepRoute
import G2Jan01W1UniformBank

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

theorem primitive_reduce (a : Fiber.G) (pos : 0<dirLen a) :
    ∃ u : Fiber.G,∃ k : Nat, Primitive u ∧ 0<k ∧ a.1=k*u.1 ∧ a.2=k*u.2 ∧ dirLen u≤dirLen a := by
  let k := Nat.gcd a.1 a.2
  have kp : 0<k := by
    unfold dirLen at pos
    by_cases h : 0<a.1
    · exact Nat.gcd_pos_of_pos_left _ h
    · exact Nat.gcd_pos_of_pos_right _ (by omega)
  let u := (a.1/k,a.2/k)
  have up : Primitive u := Nat.coprime_div_gcd_div_gcd kp
  have e1 : a.1=k*u.1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have e2 : a.2=k*u.2 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have eq : dirLen a=k*dirLen u := by simp only [dirLen,e1,e2,Nat.mul_add]
  have le := Nat.mul_le_mul_right (dirLen u) kp
  rw [Nat.one_mul,←eq] at le
  exact ⟨u,k,up,kp,e1,e2,le⟩

theorem scale_det_left {u a p : Fiber.G} {k : Nat} (e1 : a.1=k*u.1) (e2 : a.2=k*u.2) :
    detN a p=(k:Int)*detN u p := by
  simp only [detN,height,inc,e1,e2,Int.ofNat_mul,Int.mul_sub,Int.mul_assoc]

theorem scale_det_right {u a p : Fiber.G} {k : Nat} (e1 : a.1=k*u.1) (e2 : a.2=k*u.2) :
    detN p a=(k:Int)*detN p u := by
  simp only [detN,height,inc,e1,e2,Int.ofNat_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem det_reverse (a b : Fiber.G) : detN a b= -detN b a := by
  simp [detN,height,inc,Int.mul_comm]

theorem primitive_parallel_eq {a b : Fiber.G} (ha : Primitive a) (hb : Primitive b) (h : detN a b=0) :
    a=b := by
  obtain ⟨k,r,s⟩ := primitive_parallel_scale a b ha h
  unfold Primitive at ha hb
  rw [r,s,Nat.gcd_mul_left,ha,Nat.mul_one] at hb
  apply Prod.ext <;> simp [r,s,hb]

def ActualDirection (G : Graph n) (u : Fiber.G) : Prop :=
    Primitive u ∧ dirLen u≤n ∧ ∃ z,EligibleZero G u z

noncomputable def directions (G : Graph n) : List Fiber.G := by
  classical
  exact ((List.range (n+1)).flatMap (fun a=>(List.range (n+1)).map (fun b=>(a,b)))).filter
    (fun u=>decide (ActualDirection G u))

theorem directions_spec (G : Graph n) (u : Fiber.G) :
    u∈directions G ↔ ActualDirection G u := by
  classical
  rw [directions,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨List.mem_flatMap.mpr ⟨u.1,List.mem_range.mpr (by
      have le := h.2.1
      unfold dirLen at le
      omega),List.mem_map.mpr ⟨u.2,List.mem_range.mpr (by
        have le := h.2.1
        unfold dirLen at le
        omega),rfl⟩⟩,h⟩

theorem nonpositive_closed_height (u : Fiber.G)
    (neg : ∀ x p,SimpleCycle G x p→detWalk u p≤0)
    {x : Fin n} {p : List (Step n)} (tr : Trace G x p x) : detWalk u p≤0 := by
  have neg' : NonnegativeCycles (swappedGraph G) (swappedVector u) := by
    intro r q cy
    have old := swap_simple_actual cy
    rw [graph_swap_twice] at old
    have h := neg r _ old
    have e := detWalk_swap (swappedVector u) q
    rw [swap_vector_twice] at e
    omega
  have hs := trace_reduced_nonnegative _ (actualPotential_nonnegative neg') (swap_trace_actual tr)
  rw [detWalk_swap] at hs
  omega

theorem actual_route_extreme_direction {seed : Fin n} {old : List (Step n)} (u : Fiber.G)
    (up : Primitive u) (A : Circle (routeGraph G seed old))
    (parallel : detWalk u A.trace=0)
    (side : NonnegativeCycles (routeGraph G seed old) u ∨
      (∀ x p,SimpleCycle (routeGraph G seed old) x p→detWalk u p≤0)) :
    ActualDirection G u := by
  let R := routeGraph G seed old
  have cG := subgraph_cycle (routeGraph_sub G seed old) A.simple
  have full := routeGraph_full G seed old A.root A.trace A.simple.2.1 A.simple.1
  have face : OneSided G u A.root := by
    rcases side with pos|neg
    · exact Or.inl (fun x p tr same=>by
        have rt := complete_component_trace full same same tr
        have h := trace_reduced_nonnegative _ (actualPotential_nonnegative pos) rt
        omega)
    · exact Or.inr (fun x p tr same=>
        nonpositive_closed_height u neg (complete_component_trace full same same tr))
  have eligible := eligible_from_actual_cycle face cG parallel
  obtain ⟨k,e1,e2⟩ := primitive_parallel_scale u (circleVector A.trace) up parallel
  have lenEq : dirLen (circleVector A.trace)=k*dirLen u := by simp [dirLen,e1,e2,Nat.mul_add]
  have kl : 0<k := by
    by_contra h
    have eq : k=0 := by omega
    have pos := A.simple.1
    have p := counts_length A.trace
    rw [eq,Nat.zero_mul] at lenEq
    simp only [dirLen,circleVector] at lenEq
    omega
  have le := Nat.mul_le_mul_right (dirLen u) kl
  rw [Nat.one_mul,←lenEq] at le
  exact ⟨up,le.trans (cycleVector_le A.simple),A.root,eligible⟩

noncomputable def slope (a : Fiber.G) : ℝ := (a.2:ℝ)/(dirLen a:ℝ)

theorem slope_le_det {a b : Fiber.G} (ap : 0<dirLen a) (bp : 0<dirLen b) :
    slope a≤slope b↔0≤detN a b := by
  unfold slope
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr ap) (Nat.cast_pos.mpr bp)]
  have h : (a.2:ℝ)*(dirLen b:ℝ)≤(b.2:ℝ)*(dirLen a:ℝ) ↔
      (a.2:ℝ)*(b.1:ℝ)≤(b.2:ℝ)*(a.1:ℝ) := by
    simp only [dirLen,Nat.cast_add,mul_add]
    rw [mul_comm (b.2:ℝ) (a.2:ℝ)]
    exact add_le_add_iff_right _
  rw [h]
  unfold detN height inc
  rw [sub_nonneg]
  change (a.2:ℝ)*(b.1:ℝ)≤(b.2:ℝ)*(a.1:ℝ) ↔ (a.2:Int)*(b.1:Int)≤(a.1:Int)*(b.2:Int)
  rw [mul_comm (b.2:ℝ) (a.1:ℝ)]
  constructor <;> intro h <;> exact_mod_cast h

theorem minChoiceOrd {α β : Type} [LinearOrder β] (ls : List α) (f : α→β) (ne : ls≠[]) :
    ∃ a∈ls,∀ b∈ls,f a≤f b := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    by_cases h0 : ls=[]
    · subst ls
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,hb,lb⟩ := ih h0
      rcases le_total (f a) (f b) with h|h
      · refine ⟨a,by simp,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · rfl
        · exact h.trans (lb c hc)
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact h
        · exact lb c hc

theorem positive_cycle_len {x : Fin n} {p : List (Step n)} (h : SimpleCycle G x p) :
    0<dirLen (circleVector p) := by simpa [dirLen,circleVector,counts_length] using h.1

/-- Choose both extreme rays among real original circles of the
selected route graph. Their primitive directions belong to the
canonical list of actual full-graph SCC extreme directions. -/
theorem route_extreme_circles (G : Graph n) (seed : Fin n) (old : List (Step n))
    (has : ∃ x p,SimpleCycle (routeGraph G seed old) x p) :
    ∃ A B : Circle (routeGraph G seed old), ∃ u v : Fiber.G, ∃ k l : Nat,
      ActualDirection G u ∧ ActualDirection G v ∧ 0<k ∧ 0<l ∧
      (circleVector A.trace).1=k*u.1 ∧ (circleVector A.trace).2=k*u.2 ∧
      (circleVector B.trace).1=l*v.1 ∧ (circleVector B.trace).2=l*v.2 ∧
      (∀ x p,SimpleCycle (routeGraph G seed old) x p → 0≤detWalk u p ∧ detWalk v p≤0) := by
  let R := routeGraph G seed old
  let Ds := selectedVectors R (fun _ _=>True)
  obtain ⟨x,p,cyc⟩ := has
  have m : circleVector p∈Ds := (selectedVectors_iff _ _ _).mpr ⟨x,p,cyc,True.intro,rfl⟩
  have ne : Ds≠[] := by intro h; rw [h] at m; exact List.not_mem_nil m
  obtain ⟨a,ma,lower⟩ := minChoiceOrd Ds slope ne
  obtain ⟨b,mb,upper⟩ := minChoiceOrd Ds (fun v=> -slope v) ne
  obtain ⟨r,pa,ca,_,ea⟩ := (selectedVectors_iff _ _ _).mp ma
  obtain ⟨s,pb,cb,_,eb⟩ := (selectedVectors_iff _ _ _).mp mb
  let A : Circle R := ⟨r,pa,ca⟩
  let B : Circle R := ⟨s,pb,cb⟩
  have ap : 0<dirLen a := by rw [ea]; exact positive_cycle_len ca
  have bp : 0<dirLen b := by rw [eb]; exact positive_cycle_len cb
  obtain ⟨u,k,up,kp,ar,ab,_⟩ := primitive_reduce a ap
  obtain ⟨v,l,vp,lp,br,bb,_⟩ := primitive_reduce b bp
  have sides : ∀ x p,SimpleCycle R x p → 0≤detWalk u p ∧ detWalk v p≤0 := by
    intro x p h
    have hp : 0<dirLen (circleVector p) := positive_cycle_len h
    have m : circleVector p∈Ds := (selectedVectors_iff _ _ _).mpr ⟨x,p,h,True.intro,rfl⟩
    have lower' := (slope_le_det ap hp).mp (lower _ m)
    have upper' := (slope_le_det hp bp).mp (neg_le_neg_iff.mp (upper _ m))
    rw [scale_det_left ar ab] at lower'
    rw [scale_det_right br bb] at upper'
    rw [det_reverse (circleVector p) v] at upper'
    have k0 : 0<(k:Int) := by omega
    have l0 : 0<(l:Int) := by omega
    constructor
    · change 0≤detN u (circleVector p)
      by_contra h
      have e := Int.mul_neg_of_pos_of_neg k0 (show detN u (circleVector p)<0 by omega)
      omega
    · change detN v (circleVector p)≤0
      by_contra h
      have e := Int.mul_neg_of_pos_of_neg l0 (show -detN v (circleVector p)<0 by omega)
      omega
  have aZero : detWalk u A.trace=0 := by
    change detN u (circleVector pa)=0
    rw [←ea,scale_det_right ar ab]
    simp [detN,height,inc,Int.mul_comm]
  have bZero : detWalk v B.trace=0 := by
    change detN v (circleVector pb)=0
    rw [←eb,scale_det_right br bb]
    simp [detN,height,inc,Int.mul_comm]
  have ua := actual_route_extreme_direction u up A aZero (Or.inl (fun x p h=>(sides x p h).1))
  have vb := actual_route_extreme_direction v vp B bZero (Or.inr (fun x p h=>(sides x p h).2))
  exact ⟨A,B,u,v,k,l,ua,vb,kp,lp,by simpa [A,←ea] using ar,by simpa [A,←ea] using ab,
    by simpa [B,←eb] using br,by simpa [B,←eb] using bb,sides⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.route_extreme_circles
#print axioms ILR.G2Jan01.W1.actual_route_extreme_direction
#print axioms ILR.G2Jan01.W1.primitive_parallel_eq
