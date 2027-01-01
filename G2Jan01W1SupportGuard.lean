import G2Jan01W1ClassA

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

noncomputable def Period (G : Graph n) (u : Fiber.G) := directionBank (canonicalBank G u)*dirLen u

/-- A finite signed sum of genuinely paid canonical directional moves. -/
inductive CommonShift (G : Graph n) : V→Prop where
  | zero : CommonShift G (0,0)
  | add {w : V} {u : Fiber.G} {k : Int} : CommonShift G w → ActualDirection G u →
      CommonShift G (plus w (scale (k*(directionBank (canonicalBank G u):Int)) (inc u)))

theorem CommonShift.neg {w : V} (h : CommonShift G w) :
    CommonShift G (scale (-1) w) := by
  induction h with
  | zero =>
    have e : scale (-1) (0,0)=(0,0) := by ext <;> simp [scale]
    rw [e]; exact .zero
  | @add w u k old act ih =>
    have e : scale (-1) (plus w (scale (k*(directionBank (canonicalBank G u):Int)) (inc u))) =
      plus (scale (-1) w) (scale ((-k)*(directionBank (canonicalBank G u):Int)) (inc u)) := by
        ext <;> simp [scale,plus] <;> ring
    rw [e]
    exact .add ih act

theorem common_shift_route (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    {x y : Fin n} {old : List (Step n)} (tr : Trace G x old y)
    (C D : Circle (routeGraph G x old))
    (independent : detN (circleVector C.trace) (circleVector D.trace)≠0)
    {w : V} (shift : CommonShift G w) :
    w∈Gamma (routeGraph G x old) Finset.univ := by
  induction shift with
  | zero => exact (Gamma _ _).zero_mem
  | @add w u m old act ih =>
    have h := directional_shift_route A k pack tr C D independent u act
    have hm := (Gamma _ Finset.univ).zsmul_mem h m
    have eq : m • scale (directionBank (canonicalBank G u)) (inc u)=
        scale (m*(directionBank (canonicalBank G u):Int)) (inc u) := by
      ext <;> simp [scale,zsmul_eq_mul,mul_assoc]
    rw [eq] at hm
    exact (Gamma _ _).add_mem ih hm

def Near (M : Nat) (u p : Fiber.G) : Prop :=
    -(M:Int)≤detN u p ∧ detN u p≤M

/-- All original primitive extreme heights preserve either the exact
band coordinate and length residue, or a strict interior/exterior sign
with unchanged M-margin. This is the guard required by all true routes. -/
def Guard (G : Graph n) (M : Nat) (p q : Fiber.G) : Prop :=
  ∀ u,ActualDirection G u→
    (detN u p=detN u q ∧ dirLen p%(Period G u)=dirLen q%(Period G u)) ∨
    ((M:Int)<detN u p ∧ (M:Int)<detN u q) ∨
    (detN u p< -(M:Int) ∧ detN u q< -(M:Int))

theorem guard_near {M : Nat} {u p q : Fiber.G} (g : Guard G M p q)
    (actual : ActualDirection G u) (near : Near M u p) :
    detN u p=detN u q ∧ dirLen p%(Period G u)=dirLen q%(Period G u) := by
  rcases g u actual with h|h|h
  · exact h
  · exact False.elim (not_lt_of_ge near.2 h.1)
  · exact False.elim (not_lt_of_ge near.1 h.1)

theorem guard_positive {M : Nat} {u p q : Fiber.G} (g : Guard G M p q)
    (actual : ActualDirection G u) (h : (M:Int)<detN u p) : (M:Int)<detN u q := by
  rcases g u actual with eq|pos|neg
  · rwa [←eq.1]
  · exact pos.2
  · omega

theorem guard_negative {M : Nat} {u p q : Fiber.G} (g : Guard G M p q)
    (actual : ActualDirection G u) (h : detN u p< -(M:Int)) : detN u q< -(M:Int) := by
  rcases g u actual with eq|pos|neg
  · rwa [←eq.1]
  · omega
  · exact neg.2

theorem guard_symm {M : Nat} {p q : Fiber.G} (g : Guard G M p q) : Guard G M q p := by
  intro u hu
  rcases g u hu with eq|po|ne
  · exact Or.inl ⟨eq.1.symm,eq.2.symm⟩
  · exact Or.inr (Or.inl ⟨po.2,po.1⟩)
  · exact Or.inr (Or.inr ⟨ne.2,ne.1⟩)

theorem actual_input_height_lower {u : Fiber.G} (du : dirLen u≤n)
    (nn : NonnegativeCycles G u) {x y : Fin n} {p : List (Step n)}
    (tr : Trace G x p y) (c : Bool) :
    -((n:Int)*n)≤detN u (totalRed c p,totalBlue c p) := by
  obtain ⟨q,hq,nd,he⟩ := decompose_short_height tr nn
  have hl := nodup_length_le_fin nd
  have hp : dirLen (totalRed c q,totalBlue c q)≤n := by
    have le : q.length+1≤n := by simpa [Nat.add_comm] using hl
    exact (total_counts_length c q).le.trans le
  have b := (natHeight_bound u (totalRed c q,totalBlue c q)).1
  have h1 : len (inc u)≤(n:Int) := by simpa [len,inc,dirLen] using (Int.ofNat_le.mpr du)
  have h2 : len (inc (totalRed c q,totalBlue c q))≤(n:Int) := by simpa [len,inc,dirLen] using (Int.ofNat_le.mpr hp)
  have h0 : 0≤len (inc (totalRed c q,totalBlue c q)) := by simp [len,inc]; omega
  have mm := Int.mul_le_mul h1 h2 h0 (by omega : 0≤(n:Int))
  have e := input_height_exact u c q
  have e' := input_height_exact u c p
  change -(len (inc u)*len (inc (totalRed c q,totalBlue c q)))≤detN u (totalRed c q,totalBlue c q) at b
  omega

theorem actual_input_height_upper {u : Fiber.G} (du : dirLen u≤n)
    (nn : ∀ x p,SimpleCycle G x p→detWalk u p≤0)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) (c : Bool) :
    detN u (totalRed c p,totalBlue c p)≤(n:Int)*n := by
  have pos : NonnegativeCycles (swappedGraph G) (swappedVector u) := by
    intro x q h
    have hh := swap_simple_actual h
    rw [graph_swap_twice] at hh
    have e := detWalk_swap (swappedVector u) q
    rw [swap_vector_twice] at e
    have l := nn _ _ hh
    omega
  have bound := actual_input_height_lower (u:=swappedVector u)
    (by simpa [dirLen_swap] using du) pos (swap_trace_actual tr) (!c)
  rw [swap_totalRed,swap_totalBlue] at bound
  change -((n:Int)*n)≤detN (swappedVector u) (swappedVector (totalRed c p,totalBlue c p)) at bound
  rw [swap_det] at bound
  omega

theorem no_cycle_path_short {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y)
    (none : ¬∃ x p,SimpleCycle G x p) : p.length+1≤n := by
  obtain ⟨D⟩ := decompose tr
  have h : D.circles=[] := by
    cases eq : D.circles with
    | nil=>rfl
    | cons C cs=>exact False.elim (none ⟨C.root,C.trace,C.simple⟩)
  have hr := D.exactRed
  have hb := D.exactBlue
  rw [h] at hr hb
  simp [rSum,bSum] at hr hb
  have e := counts_length p
  have f := counts_length D.base
  have b := nodup_length_le_fin D.baseNodup
  have b' : D.base.length+1≤n := by simpa [Nat.add_comm] using b
  omega

/-- Transfer each actual original hit by its own true route. The
near branch is exact input-inclusive band stability; the far branch
uses the signed true route lattice and the two real extreme cycles.
No fixed route abstraction is substituted for the actual inputSet. -/
theorem guarded_hit_transfer (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (p q : Fiber.G) (guard : Guard G (deepThreshold n) p q)
    (shift : CommonShift G (minus (inc q) (inc p)))
    (lp : faceThreshold n (deepThreshold n)≤dirLen p)
    (lq : faceThreshold n (deepThreshold n)≤dirLen q)
    (U : InputSupport n) (y : Fin n) (hit : inputSet G U p.1 p.2 y=true) :
    inputSet G U q.1 q.2 y=true := by
  obtain ⟨c,x,old,inputHit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U _ _ y).mp hit
  let R := routeGraph G x old
  have tR := routeGraph_trace tr
  have lenp : dirLen p=old.length+1 := by
    have e := total_counts_length c old
    rw [rr,bb] at e
    exact e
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
    have finish (r : Fiber.G) (real : ActualDirection G r)
        (face : NonnegativeCycles R r∨(∀ x p,SimpleCycle R x p→detWalk r p≤0))
        (near : Near (deepThreshold n) r p) :
        inputSet G U q.1 q.2 y=true := by
      obtain ⟨eq,cong⟩ := guard_near guard real near
      have h := actual_route_input_band_stable G r real.1 real.2.1 x old face c x y
        (deepThreshold n) p.1 p.2 q.1 q.2 near.1 near.2 eq lp lq cong
      obtain ⟨path,ht,r,b⟩ := h.mp ⟨old,tR,rr,bb⟩
      exact (inputSet_iff_physical_trace G U _ _ y).mpr
        ⟨c,x,path,inputHit,subgraph_trace (routeGraph_sub G x old) ht,r,b⟩
    by_cases nearU : Near (deepThreshold n) u p
    · exact finish u ua (Or.inl (fun x p h=>(side x p h).1)) nearU
    by_cases nearV : Near (deepThreshold n) v p
    · exact finish v va (Or.inr (fun x p h=>(side x p h).2)) nearV
    have left : (deepThreshold n:Int)<detN u p := by
      by_contra h
      exact nearU ⟨by omega,by omega⟩
    have right : detN v p< -(deepThreshold n:Int) := by
      by_contra h
      exact nearV ⟨by omega,by omega⟩
    have qa := guard_positive guard ua left
    have qb := guard_negative guard va right
    have dist : u≠v := fun h=>by rw [h] at left; omega
    have nd : detN u v≠0 := fun z=>dist (primitive_parallel_eq ua.1 va.1 z)
    have ex := (side D.root D.trace D.simple).1
    change 0≤detN u (circleVector D.trace) at ex
    rw [scale_det_right d1 d2] at ex
    have dv : 0<detN u v := by
      by_contra h
      have e := Int.mul_neg_of_pos_of_neg (show 0<(b:Int) by omega) (show detN u v<0 by omega)
      omega
    have independent : 0<detN (circleVector C.trace) (circleVector D.trace) := by
      rw [scale_det_left c1 c2,scale_det_right d1 d2]
      exact Int.mul_pos (by omega) (Int.mul_pos (by omega) dv)
    have shiftR := common_shift_route A k pack tr C D (by omega) shift
    have sr : minus (inc q) (inputVec c old)∈Gamma R Finset.univ := by
      unfold inputVec
      rwa [rr,bb]
    have la : (deepThreshold n:Int)≤detN (circleVector C.trace) q := by
      rw [scale_det_left c1 c2]
      have e := Int.mul_le_mul_of_nonneg_right (show 1≤(a:Int) by omega)
        (show 0≤detN u q by omega)
      rw [Int.one_mul] at e
      omega
    have lb : (deepThreshold n:Int)≤detN q (circleVector D.trace) := by
      rw [scale_det_right d1 d2,det_reverse q v]
      have e := Int.mul_le_mul_of_nonneg_right (show 1≤(b:Int) by omega)
        (show 0≤ -detN v q by omega)
      rw [Int.one_mul] at e
      omega
    obtain ⟨path,hpath,rp,bp⟩ := actual_deep_route_transfer tr c C D q independent sr la lb
    exact (inputSet_iff_physical_trace G U _ _ y).mpr
      ⟨c,x,path,inputHit,subgraph_trace (routeGraph_sub G x old) hpath,rp,bp⟩
  · have h := no_cycle_path_short tR has
    have ll : n<faceThreshold n (deepThreshold n) := by
      unfold faceThreshold
      have e := Nat.mul_le_mul_left n (show 1≤deepThreshold n+n+2*n*n+1 by omega)
      rw [Nat.mul_one] at e
      omega
    omega

theorem guarded_support_eq (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (p q : Fiber.G) (guard : Guard G (deepThreshold n) p q)
    (shift : CommonShift G (minus (inc q) (inc p)))
    (lp : faceThreshold n (deepThreshold n)≤dirLen p)
    (lq : faceThreshold n (deepThreshold n)≤dirLen q)
    (U : InputSupport n) (y : Fin n) : inputSet G U p.1 p.2 y=inputSet G U q.1 q.2 y := by
  have shift' := shift.neg
  have e : scale (-1) (minus (inc q) (inc p))=minus (inc p) (inc q) := by ext <;> simp [scale,minus]
  rw [e] at shift'
  have h1 := guarded_hit_transfer A k pack p q guard shift lp lq U y
  have h2 := guarded_hit_transfer A k pack q p (guard_symm guard) shift' lq lp U y
  cases hp : inputSet G U p.1 p.2 y <;> cases hq : inputSet G U q.1 q.2 y <;> simp_all

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.guarded_support_eq
#print axioms ILR.G2Jan01.W1.guarded_hit_transfer
#print axioms ILR.G2Jan01.W1.common_shift_route
