import G2Jan01W1NarrowTrim

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

def NoNarrow (G : Graph n) (M : Nat) (p : Fiber.G) : Prop :=
    ∀ u,ActualDirection G u→¬Near M u p

theorem slope_lt_det {a b : Fiber.G} (ap : 0<dirLen a) (bp : 0<dirLen b) :
    slope a<slope b↔0<detN a b := by
  constructor
  · intro h
    have le := (slope_le_det ap bp).mp h.le
    by_contra z
    have zz : detN a b=0 := by omega
    have e : 0≤detN b a := by rw [det_reverse b a,zz]; simp
    exact not_lt_of_ge ((slope_le_det bp ap).mpr e) h
  · intro h
    have le := (slope_le_det ap bp).mpr h.le
    by_contra z
    have e : slope b≤slope a := le_of_not_gt z
    have k := (slope_le_det bp ap).mp e
    rw [det_reverse b a] at k
    omega

/-- A nonempty, long, zero-narrow actual original cell must lie between
two true original directions. No synthetic coordinate-axis ray is used. -/
theorem actual_bracket_exists (p : Fiber.G) (U : InputSupport n) (y : Fin n)
    (hit : inputSet G U p.1 p.2 y=true) (long : n<dirLen p)
    (none : NoNarrow G (deepThreshold n) p) :
    ∃ a b,ActualDirection G a ∧ ActualDirection G b ∧
      0<detN a p ∧ 0<detN p b := by
  obtain ⟨c,x,old,hit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U _ _ y).mp hit
  let R := routeGraph G x old
  have tR := routeGraph_trace tr
  classical
  by_cases has : ∃ x p,SimpleCycle R x p
  · obtain ⟨C,D,u,v,a,b,ua,va,ap,bp,c1,c2,d1,d2,side⟩ := route_extreme_circles G x old has
    have Mge : (n:Int)*n≤(deepThreshold n:Int) := by
      have np : 0<n := Fin.pos x
      have n2 : n*n≤n*n*n*n := by
        have h1 := Nat.mul_le_mul_left (n*n) np
        have h2 := Nat.mul_le_mul_left (n*n*n) np
        simp only [Nat.mul_one] at h1 h2
        exact h1.trans h2
      have n6 : n*n*n*n≤6*n*n*n*n := by
        have e : 6*n*n*n*n=6*(n*n*n*n) := by ring
        rw [e]
        simpa using Nat.mul_le_mul_right (n*n*n*n) (show 1≤6 by decide)
      exact Int.ofNat_le.mpr (n2.trans (n6.trans (by unfold deepThreshold; omega)))
    have low : -((n:Int)*n)≤detN u p := by
      have h := actual_input_height_lower ua.2.1 (fun x p h=>(side x p h).1) tR c
      rwa [rr,bb] at h
    have high : detN v p≤(n:Int)*n := by
      have h := actual_input_height_upper va.2.1 (fun x p h=>(side x p h).2) tR c
      rwa [rr,bb] at h
    have l : (deepThreshold n:Int)<detN u p := by
      by_contra h
      exact none u ua ⟨by omega,by omega⟩
    have r : detN v p< -(deepThreshold n:Int) := by
      by_contra h
      exact none v va ⟨by omega,by omega⟩
    have M0 : 0≤(deepThreshold n:Int) := by omega
    refine ⟨u,v,ua,va,by omega,?_⟩
    rw [det_reverse p v]
    omega
  · have h := no_cycle_path_short tR has
    have e := total_counts_length c old
    rw [rr,bb] at e
    unfold dirLen at long
    omega

/-- Actual adjacent elements of the canonical full-graph direction list,
on the two strict sides of the original cell. For every other real ray,
the two endpoints have the same weak signed orientation. -/
theorem actual_adjacent_bracket (p : Fiber.G) (M : Nat) (pp : 0<dirLen p)
    (none : NoNarrow G M p)
    (has : ∃ a b,ActualDirection G a ∧ ActualDirection G b ∧ 0<detN a p ∧ 0<detN p b) :
    ∃ u v,ActualDirection G u ∧ ActualDirection G v ∧
      0<detN u p ∧ 0<detN p v ∧ 0<detN u v ∧
      ∀ r,ActualDirection G r→
        (0≤detN r u ∧ 0≤detN r v ∧ (M:Int)<detN r p) ∨
        (detN r u≤0 ∧ detN r v≤0 ∧ detN r p< -(M:Int)) := by
  classical
  let L := (directions G).filter (fun a=>decide (0<detN a p))
  let R := (directions G).filter (fun b=>decide (0<detN p b))
  obtain ⟨a,b,aa,bb,ap,bp⟩ := has
  have am : a∈L := List.mem_filter.mpr ⟨(directions_spec G a).mpr aa,decide_eq_true ap⟩
  have bm : b∈R := List.mem_filter.mpr ⟨(directions_spec G b).mpr bb,decide_eq_true bp⟩
  have neL : L≠[] := fun h=>by rw [h] at am; contradiction
  have neR : R≠[] := fun h=>by rw [h] at bm; contradiction
  obtain ⟨u,mu,lu⟩ := minChoiceOrd L (fun v=> -slope v) neL
  obtain ⟨v,mv,lv⟩ := minChoiceOrd R slope neR
  obtain ⟨hu,hup⟩ := List.mem_filter.mp mu
  obtain ⟨hv,hvp⟩ := List.mem_filter.mp mv
  have ua := (directions_spec G u).mp hu
  have va := (directions_spec G v).mp hv
  have up := of_decide_eq_true hup
  have vp := of_decide_eq_true hvp
  have ulen := dirLen_pos ua.1
  have vlen := dirLen_pos va.1
  have slU := (slope_lt_det ulen pp).mpr up
  have slV := (slope_lt_det pp vlen).mpr vp
  have uv := (slope_lt_det ulen vlen).mp (slU.trans slV)
  refine ⟨u,v,ua,va,up,vp,uv,?_⟩
  intro r hr
  have rlen := dirLen_pos hr.1
  have rM : (M:Int)<detN r p ∨ detN r p< -(M:Int) := by
    by_contra h
    have n := none r hr
    exact n ⟨by omega,by omega⟩
  rcases rM with positive|negative
  · have rm : r∈L := List.mem_filter.mpr ⟨(directions_spec G r).mpr hr,
        decide_eq_true (show 0<detN r p by omega)⟩
    have lower := neg_le_neg_iff.mp (lu r rm)
    exact Or.inl ⟨(slope_le_det rlen ulen).mp lower,(slope_le_det rlen vlen).mp (lower.trans (slU.trans slV).le),positive⟩
  · have rm : r∈R := List.mem_filter.mpr ⟨(directions_spec G r).mpr hr,
        decide_eq_true (by rw [det_reverse p r]; omega : 0<detN p r)⟩
    have upper := lv r rm
    have l := (slope_le_det ulen rlen).mp ((slU.trans slV).le.trans upper)
    have r := (slope_le_det vlen rlen).mp upper
    rw [det_reverse u _] at l
    rw [det_reverse v _] at r
    exact Or.inr ⟨by omega,by omega,negative⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_adjacent_bracket
#print axioms ILR.G2Jan01.W1.actual_bracket_exists
