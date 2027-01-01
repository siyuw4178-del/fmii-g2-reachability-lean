import G2Jan01W1RouteCover

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

def NonnegativeCycles (G : Graph n) (u : Fiber.G) : Prop :=
  ∀ x p,SimpleCycle G x p→0≤detWalk u p

theorem circle_height_sum_nonnegative (cs : List (Circle G))
    (nn : NonnegativeCycles G u) :
    0≤detN u (rSum cs,bSum cs) := by
  induction cs with
  | nil => simp [rSum,bSum,detN,height,inc]
  | cons C cs ih =>
    have h := nn C.root C.trace C.simple
    have eq : detN u (rSum (C::cs),bSum (C::cs)) =
        detWalk u C.trace + detN u (rSum cs,bSum cs) := by
      simp only [rSum,bSum,List.map_cons,List.sum_cons,detWalk,detN,height,inc,circleVector,Int.ofNat_add,Int.mul_add]
      omega
    rw [eq]
    omega

theorem decompose_short_height {x y : Fin n} {p : List (Step n)}
    (tr : Trace G x p y) (nn : NonnegativeCycles G u) :
    ∃ q, Trace G x q y ∧ (x::vertices q).Nodup ∧ detWalk u q≤detWalk u p := by
  obtain ⟨D⟩ := decompose tr
  have c := circle_height_sum_nonnegative (u:=u) D.circles nn
  have e : detWalk u p=detWalk u D.base+detN u (rSum D.circles,bSum D.circles) := by
    simp only [detWalk,detN,height,inc,circleVector,D.exactRed,D.exactBlue,Int.ofNat_add,Int.mul_add]
    omega
  exact ⟨D.base,D.baseTrace,D.baseNodup,by omega⟩

noncomputable def potentialCandidates (G : Graph n) (v : Fin n) : List (Fin n × List (Step n)) := by
  classical
  exact (List.finRange n).flatMap (fun x=>(allShortWords n n).filter
    (fun p=>decide (Trace G x p v ∧ (x::vertices p).Nodup)) |>.map (fun p=>(x,p)))

theorem potentialCandidates_spec (G : Graph n) (v x : Fin n) (p : List (Step n)) :
    (x,p)∈potentialCandidates G v ↔ Trace G x p v ∧ (x::vertices p).Nodup := by
  classical
  constructor
  · intro hm
    obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp hm
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
    have e := (List.mem_filter.mp hq).2
    cases eq
    exact of_decide_eq_true e
  · rintro ⟨h,nd⟩
    have b := nodup_length_le_fin nd
    apply List.mem_flatMap.mpr
    exact ⟨x,by simp,List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨mem_allShortWords p n (by simpa [Nat.add_comm] using (show p.length≤n by
        have e : p.length+1≤n := by simpa [Nat.add_comm] using b
        omega)),decide_eq_true ⟨h,nd⟩⟩,rfl⟩⟩

theorem minChoice {α : Type} (ls : List α) (f : α→Int) (ne : ls≠[]) :
    ∃ a∈ls, ∀ b∈ls,f a≤f b := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    by_cases h0 : ls=[]
    · subst ls
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,hb,lb⟩ := ih h0
      by_cases le : f a≤f b
      · refine ⟨a,by simp,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · rfl
        · exact le.trans (lb x hx)
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · omega
        · exact lb _ hx

theorem potential_min_exists (G : Graph n) (u : Fiber.G) (v : Fin n) :
    ∃ a∈potentialCandidates G v,∀ b∈potentialCandidates G v,detWalk u a.2≤detWalk u b.2 := by
  have h := (potentialCandidates_spec G v v []).mpr ⟨.nil _,by simp [vertices]⟩
  exact minChoice _ _ (fun e=>by rw [e] at h; contradiction)

noncomputable def actualPotential (G : Graph n) (u : Fiber.G) (v : Fin n) : Int :=
  detWalk u (Classical.choose (potential_min_exists G u v)).2

theorem actualPotential_attained (G : Graph n) (u : Fiber.G) (v : Fin n) :
    ∃ x p, Trace G x p v ∧ (x::vertices p).Nodup ∧ actualPotential G u v=detWalk u p := by
  let a := Classical.choose (potential_min_exists G u v)
  have h := (Classical.choose_spec (potential_min_exists G u v)).1
  have e := (potentialCandidates_spec _ _ _ _).mp h
  exact ⟨a.1,a.2,e.1,e.2,rfl⟩

theorem actualPotential_lower {x y : Fin n} {p : List (Step n)} (nn : NonnegativeCycles G u)
    (tr : Trace G x p y) : actualPotential G u y≤detWalk u p := by
  obtain ⟨q,hq,nd,h⟩ := decompose_short_height tr nn
  have m := (Classical.choose_spec (potential_min_exists G u y)).2 (x,q)
    ((potentialCandidates_spec _ _ _ _).mpr ⟨hq,nd⟩)
  exact m.trans h

theorem actualPotential_nonnegative (nn : NonnegativeCycles G u) :
    ReducedNonnegative G u (actualPotential G u) := by
  intro c x y e
  obtain ⟨a,p,tr,nd,eq⟩ := actualPotential_attained G u x
  have step := tr.append (Trace.cons e (.nil _))
  have h := actualPotential_lower nn step
  rw [detWalk_append] at h
  unfold reduced
  omega

theorem short_height_budget {p : List (Step n)} (size : p.length≤n) (du : dirLen u≤n) :
    -((n:Int)*n)≤detWalk u p ∧ detWalk u p≤(n:Int)*n := by
  have cp := counts_length p
  have r : redCount p≤n := by omega
  have b : blueCount p≤n := by omega
  have ua : u.1≤n := by unfold dirLen at du; omega
  have ub : u.2≤n := by unfold dirLen at du; omega
  have aa := Nat.mul_le_mul ua b
  have bb := Nat.mul_le_mul ub r
  have aa' := Int.ofNat_le.mpr aa
  have bb' := Int.ofNat_le.mpr bb
  simp only [Int.ofNat_mul] at aa' bb'
  have p0 : 0≤(u.1:Int)*(blueCount p:Int) := Int.mul_nonneg (by omega) (by omega)
  have q0 : 0≤(u.2:Int)*(redCount p:Int) := Int.mul_nonneg (by omega) (by omega)
  simp only [detWalk,detN,height,inc,circleVector]
  omega

theorem actualPotential_bound (G : Graph n) (u : Fiber.G) (du : dirLen u≤n) (x : Fin n) :
    -((n:Int)*n)≤actualPotential G u x ∧ actualPotential G u x≤(n:Int)*n := by
  obtain ⟨v,p,tr,nd,eq⟩ := actualPotential_attained G u x
  have b := nodup_length_le_fin nd
  have b' : p.length+1≤n := by simpa [Nat.add_comm] using b
  rw [eq]
  exact short_height_budget (by omega) du

theorem directionBank_positive (G : Graph n) (u : Fiber.G) (up : Primitive u) :
    0<directionBank (canonicalBank G u) := by
  apply bankLCM_pos
  intro a ha
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
  exact (B.fee_region up).1

/-- The chosen true original route graph gets a bounded, genuinely
constructed nonnegative potential from minimum actual short paths.
Its height-band period is the original full-graph directional bank,
not a separate period that would be paid for each route. -/
theorem actual_route_height_stable (G : Graph n) (u : Fiber.G) (up : Primitive u)
    (du : dirLen u≤n) (seed : Fin n) (path : List (Step n))
    (nn : NonnegativeCycles (routeGraph G seed path) u)
    (x y : Fin n) (v : Int) (M i j : Nat) (heightHi : v≤M)
    (li : n*(M+2*n*n+1)+4*n*n≤ i) (lj : n*(M+2*n*n+1)+4*n*n≤ j)
    (same : i%(directionBank (canonicalBank G u)*dirLen u)=j%(directionBank (canonicalBank G u)*dirLen u)) :
    HeightHit (routeGraph G seed path) u x y i v↔HeightHit (routeGraph G seed path) u x y j v := by
  let h := actualPotential (routeGraph G seed path) u
  have hn : ReducedNonnegative (routeGraph G seed path) u h := actualPotential_nonnegative nn
  have hx := actualPotential_bound (routeGraph G seed path) u du x
  have hy := actualPotential_bound (routeGraph G seed path) u du y
  have b : (v+h x-h y).toNat≤M+2*n*n := by
    change -((n:Int)*n)≤h x ∧ h x≤(n:Int)*n at hx
    change -((n:Int)*n)≤h y ∧ h y≤(n:Int)*n at hy
    have t : v+h x-h y≤((M+2*n*n:Nat):Int) := by
      simp only [Int.ofNat_add,Int.ofNat_mul]
      change v+h x-h y≤(M:Int)+2*(n:Int)*n
      have e : (2:Int)*n*n=2*((n:Int)*n) := by ring
      rw [e]
      omega
    omega
  exact weighted_height_stable hn (Nat.mul_pos (directionBank_positive G u up) (dirLen_pos up))
    (actual_route_cover hn up) x y v _ i j b li lj same

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actualPotential_nonnegative
#print axioms ILR.G2Jan01.W1.actualPotential_bound
#print axioms ILR.G2Jan01.W1.actual_route_height_stable
