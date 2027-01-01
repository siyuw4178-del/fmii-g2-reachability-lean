import G2Jan01W1RoutePotential
import G2Jan01K2ColorSwap

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G R : Graph n} {u : Fiber.G}

theorem same_swap {a b : Fin n} (h : SameSCC G a b) : SameSCC (swappedGraph G) a b := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact ⟨⟨swappedTrace p,swap_trace_actual hp⟩,⟨swappedTrace q,swap_trace_actual hq⟩⟩

theorem detWalk_swap (u : Fiber.G) (p : List (Step n)) :
    detWalk (swappedVector u) (swappedTrace p) = -detWalk u p := by
  rw [detWalk,swap_circleVector,swap_det]
  rfl

theorem primitive_swap (u : Fiber.G) (up : Primitive u) : Primitive (swappedVector u) := by
  simpa [Primitive,swappedVector,Nat.gcd_comm] using up

theorem dirLen_swap (u : Fiber.G) : dirLen (swappedVector u)=dirLen u := by
  simp [dirLen,swappedVector,Nat.add_comm]

theorem swap_zero_sub (G : Graph n) (u : Fiber.G) :
    Subgraph (swappedGraph (zeroGraph G u)) (zeroGraph (swappedGraph G) (swappedVector u)) := by
  intro c x y e
  have orig : edge (zeroGraph G u) (!c) x y=true := by
    cases c <;> simpa [edge,swappedGraph] using e
  obtain ⟨e,p,hp,z⟩ := (zeroGraph_spec G u (!c) x y).mp orig
  have hstep : edge (swappedGraph G) c x y=true := by
    cases c <;> simpa [edge,swappedGraph] using e
  refine (zeroGraph_spec _ _ _ _ _).mpr ⟨hstep,swappedTrace p,swap_trace_actual hp,?_⟩
  have h := detWalk_swap u ([(!c,y)]++p)
  have eq : swappedTrace ([(!c,y)]++p)=[(c,y)]++swappedTrace p := by
    cases c <;> simp [swappedTrace]
  rwa [eq,z,Int.neg_zero] at h

theorem swap_zero_back_sub (G : Graph n) (u : Fiber.G) :
    Subgraph (swappedGraph (zeroGraph (swappedGraph G) (swappedVector u))) (zeroGraph G u) := by
  have h := swap_zero_sub (swappedGraph G) (swappedVector u)
  rw [graph_swap_twice,swap_vector_twice] at h
  exact h

theorem swap_zero_rootGcd_div (G : Graph n) (u : Fiber.G) (r : Fin n) :
    rootGcd (zeroGraph (swappedGraph G) (swappedVector u)) r ∣ rootGcd (zeroGraph G u) r := by
  apply dvd_gcd_of_all
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨tr,pos,len⟩ := (rootWords_spec r p).mp hp
  have tr' := subgraph_trace (swap_zero_sub G u) (swap_trace_actual tr)
  have div := rootGcd_short_loop tr' (by simpa using len)
  simpa only [swap_length] using div

/-- Arbitrary orientation: the actual original global bank pays a complete
route's compatible zero SCC. This is independent of the sign of its
nonnegative reweighting and does not assume global compatibility. -/
theorem original_bank_compatible_root (sub : Subgraph R G) (full : FullAtCyclic R G)
    (up : Primitive u) {r x : Fin n} {p : List (Step n)}
    (face : OneSided R u r)
    (same : SameSCC (zeroGraph R u) r x) (cyc : SimpleCycle (zeroGraph R u) x p) :
    rootGcd (zeroGraph R u) r∣directionBank (canonicalBank G u)*dirLen u := by
  have sR : SameSCC R r x := zero_same_original same
  have cyR := subgraph_cycle (zeroGraph_sub R u) cyc
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sR
  have fullR := full r (a++p++b) ((ha.append cyR.2.1).append hb) (by
    have := cyc.1
    simp only [List.length_append]
    omega)
  have originalSome (z : Fin n) (q : List (Step n)) (tr : Trace G z q z) (sx : SameSCC G r z) :
      Trace R z q z ∧ SameSCC R r z := by
    have save := sx
    obtain ⟨⟨p,hp⟩,⟨q',hq⟩⟩ := save
    exact ⟨complete_component_trace fullR sx sx tr,
      ⟨⟨p,complete_component_trace fullR (same_refl r) sx hp⟩,
        ⟨q',complete_component_trace fullR sx (same_refl r) hq⟩⟩⟩
  have originalFace : OneSided G u r := by
    rcases face with pos|neg
    · exact Or.inl (fun z q tr sx => pos z q (originalSome z q tr sx).1 (originalSome z q tr sx).2)
    · exact Or.inr (fun z q tr sx => neg z q (originalSome z q tr sx).1 (originalSome z q tr sx).2)
  let C : Circle (zeroGraph G u) := ⟨x,p,subgraph_cycle (zeroGraph_sub_of_sub sub) cyc⟩
  have sZ : SameSCC (zeroGraph G u) r x := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := same
    exact ⟨⟨a,subgraph_trace (zeroGraph_sub_of_sub sub) ha⟩,
      ⟨b,subgraph_trace (zeroGraph_sub_of_sub sub) hb⟩⟩
  have inside : CircleRegion (component (zeroGraph G u) r) C :=
    fun v hv => (component_mem _ _).mpr (same_trans sZ (circle_state_same C v hv))
  have eligible : EligibleZero G u r := ⟨originalFace,C,inside⟩
  have divRG : rootGcd (zeroGraph R u) r∣rootGcd (zeroGraph G u) r := by
    apply dvd_gcd_of_all
    intro m hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨tr,pos,len⟩ := (rootWords_spec r q).mp hq
    have qG := subgraph_trace (zeroGraph_sub G u) tr
    have qR := complete_component_trace fullR (same_refl r) (same_refl r) qG
    have height0 := zero_closed_height originalFace (same_refl r) tr
    exact rootGcd_short_loop (zero_closed_trace qR height0) len
  have divPeriod := rootGcd_div_directionPeriod (zeroGraph G u) r u up
    (zero_component_all originalFace (same_refl r))
  obtain ⟨B,hB,_,_,fee,_⟩ := canonical_zero_cover r eligible
  have bd : B.fee∣directionBank (canonicalBank G u) :=
    bankLCM_dvd (List.mem_map.mpr ⟨B,hB,rfl⟩ : B.fee∈(canonicalBank G u).map Bill.fee)
  rw [fee] at bd
  exact dvd_trans divRG (dvd_trans divPeriod (Nat.mul_dvd_mul bd (dvd_refl _)))

theorem negative_route_cover (sub : Subgraph R G) (full : FullAtCyclic R G)
    (up : Primitive u) {h : Fin n→Int}
    (hn : ReducedNonnegative (swappedGraph R) (swappedVector u) h) :
    RootPeriodCover (swappedGraph R) (swappedVector u) h (directionBank (canonicalBank G u)*dirLen u) := by
  intro r x p same cyc
  have sr := reduced_same_canonical same
  have sr' := same_swap sr
  have srR : SameSCC (zeroGraph R u) r x := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sr'
    exact ⟨⟨a,subgraph_trace (swap_zero_back_sub R u) ha⟩,
      ⟨b,subgraph_trace (swap_zero_back_sub R u) hb⟩⟩
  have z : detWalk (swappedVector u) p=0 := by
    have h0 := zeroReduced_trace_cost cyc.2.1
    omega
  have cyZ := zero_cycle_lift (subgraph_cycle (zeroReduced_sub _ _ _) cyc) z
  have cyR := subgraph_cycle (swap_zero_back_sub R u) (swap_simple_actual cyZ)
  have face : OneSided R u r := Or.inr (by
    intro x p tr _
    have tr' := swap_trace_actual tr
    have h' := trace_reduced_nonnegative h hn tr'
    rw [detWalk_swap] at h'
    omega)
  exact dvd_trans (swap_zero_rootGcd_div R u r) (original_bank_compatible_root sub full up face srR cyR)

theorem HeightHit_swap (G : Graph n) (u : Fiber.G) (x y : Fin n) (k : Nat) (v : Int) :
    HeightHit G u x y k v↔HeightHit (swappedGraph G) (swappedVector u) x y k (-v) := by
  constructor
  · rintro ⟨p,hp,len,e⟩
    exact ⟨swappedTrace p,swap_trace_actual hp,by simpa using len,by rw [detWalk_swap,e]⟩
  · rintro ⟨p,hp,len,e⟩
    have h := swap_trace_actual hp
    rw [graph_swap_twice] at h
    refine ⟨swappedTrace p,h,by simpa using len,?_⟩
    have e' := detWalk_swap (swappedVector u) p
    rw [swap_vector_twice,e,Int.neg_neg] at e'
    exact e'

theorem actual_route_height_stable_negative (G : Graph n) (u : Fiber.G) (up : Primitive u)
    (du : dirLen u≤n) (seed : Fin n) (path : List (Step n))
    (nn : ∀ x p,SimpleCycle (routeGraph G seed path) x p→detWalk u p≤0)
    (x y : Fin n) (v : Int) (M i j : Nat) (heightLo : -(M:Int)≤v)
    (li : n*(M+2*n*n+1)+4*n*n≤ i) (lj : n*(M+2*n*n+1)+4*n*n≤ j)
    (same : i%(directionBank (canonicalBank G u)*dirLen u)=j%(directionBank (canonicalBank G u)*dirLen u)) :
    HeightHit (routeGraph G seed path) u x y i v↔HeightHit (routeGraph G seed path) u x y j v := by
  let R := routeGraph G seed path
  let R' := swappedGraph R
  let u' := swappedVector u
  have nneg : NonnegativeCycles R' u' := by
    intro x p hp
    have cy := swap_simple_actual hp
    change SimpleCycle (swappedGraph (swappedGraph R)) x (swappedTrace p) at cy
    rw [graph_swap_twice] at cy
    have h := nn x _ cy
    have e := detWalk_swap u' p
    change detWalk (swappedVector (swappedVector u)) (swappedTrace p)= -detWalk u' p at e
    rw [swap_vector_twice] at e
    omega
  let h := actualPotential R' u'
  have hn : ReducedNonnegative R' u' h := actualPotential_nonnegative nneg
  have du' : dirLen u'≤n := by simpa [u',dirLen_swap] using du
  have hx := actualPotential_bound R' u' du' x
  have hy := actualPotential_bound R' u' du' y
  have b : (-v+h x-h y).toNat≤M+2*n*n := by
    change -((n:Int)*n)≤h x ∧ h x≤(n:Int)*n at hx
    change -((n:Int)*n)≤h y ∧ h y≤(n:Int)*n at hy
    have t : -v+h x-h y≤((M+2*n*n:Nat):Int) := by
      simp only [Int.ofNat_add,Int.ofNat_mul]
      change -v+h x-h y≤(M:Int)+2*(n:Int)*n
      have e : (2:Int)*n*n=2*((n:Int)*n) := by ring
      rw [e]
      omega
    omega
  have hS := weighted_height_stable hn (Nat.mul_pos (directionBank_positive G u up) (dirLen_pos up))
    (negative_route_cover (routeGraph_sub G seed path) (routeGraph_full G seed path) up hn)
    x y (-v) _ i j b li lj same
  exact (HeightHit_swap R u x y i v).trans (hS.trans (HeightHit_swap R u x y j v).symm)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_route_height_stable_negative
#print axioms ILR.G2Jan01.W1.negative_route_cover
#print axioms ILR.G2Jan01.W1.original_bank_compatible_root
