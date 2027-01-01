import G2Jan01W1ActualIndex
import Mathlib.Tactic.Ring

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton

theorem sum_cycles_gamma {G : Graph n} {S : Finset (Fin n)} (cs : List (Circle G))
    (h : ∀ C∈cs, CircleRegion S C) :
    inc (rSum cs,bSum cs)∈Gamma G S := by
  induction cs with
  | nil =>
    change (0:V)∈Gamma G S
    exact (Gamma G S).zero_mem
  | cons C cs ih =>
    have c := cycle_mem_gamma (S:=S) (G:=G) (u:=C.root) (p:=C.trace) ⟨C.simple,h C (by simp)⟩
    have s := ih (fun D hD => h D (List.mem_cons_of_mem _ hD))
    have e : inc (rSum (C::cs),bSum (C::cs))=inc (circleVector C.trace)+inc (rSum cs,bSum cs) := by
      ext <;> simp [inc,circleVector,rSum,bSum,List.sum_cons,Int.ofNat_add]
    rw [e]
    exact (Gamma G S).add_mem c s

theorem closed_walk_gamma {G : Graph n} {S : Finset (Fin n)} {u : Fin n}
    {p : List (Step n)} (hp : Trace G u p u) (inside : InRegion S u p) :
    inc (circleVector p)∈Gamma G S := by
  obtain ⟨D⟩ := decompose hp
  have e := List.length_eq_zero_iff.mp (closed_base_zero D)
  have r := D.exactRed
  have b := D.exactBlue
  rw [e] at r b
  simp only [redCount,blueCount,Nat.zero_add] at r b
  have m := (base_region D S inside).2.2
  change inc (redCount p,blueCount p)∈Gamma G S
  rw [r,b]
  exact sum_cycles_gamma D.circles m

def ClosedGamma (G : Graph n) (S : Finset (Fin n)) : AddSubgroup V :=
  AddSubgroup.closure {z | ∃ u p, Trace G u p u ∧ InRegion S u p ∧ z=inc (circleVector p)}

/-- Exact original closed-walk lattice is the simple cycle lattice. -/
theorem closed_gamma_eq (G : Graph n) (S : Finset (Fin n)) :
    ClosedGamma G S=Gamma G S := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨u,p,h,ins,rfl⟩
    exact closed_walk_gamma h ins
  · apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨u,p,⟨h,ins⟩,rfl⟩
    apply AddSubgroup.subset_closure
    refine ⟨u,p,h.2.1,?_,rfl⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ins _ (Trace.end_in_dest h.2.1 h.1)
    · exact ins _ hv

def Subgraph (Z G : Graph n) : Prop :=
    ∀ c x y, edge Z c x y=true → edge G c x y=true

theorem subgraph_trace {Z G : Graph n} (sub : Subgraph Z G)
    {u v : Fin n} {p : List (Step n)} (h : Trace Z u p v) : Trace G u p v := by
  induction h with
  | nil v => exact .nil v
  | cons h _ ih => exact .cons (sub _ _ _ h) ih

theorem subgraph_cycle {Z G : Graph n} (sub : Subgraph Z G)
    {u : Fin n} {p : List (Step n)} (h : SimpleCycle Z u p) : SimpleCycle G u p :=
  ⟨h.1,subgraph_trace sub h.2.1,h.2.2⟩

theorem subgraph_gamma {Z G : Graph n} (sub : Subgraph Z G) {S T : Finset (Fin n)}
    (incR : S⊆T) : Gamma Z S≤Gamma G T := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨u,p,⟨h,inside⟩,rfl⟩
  exact cycle_mem_gamma ⟨subgraph_cycle sub h, fun v hv => incR (inside v hv)⟩

def dirLen (u : Fiber.G) : Nat := u.1+u.2
def Primitive (u : Fiber.G) : Prop := Nat.gcd u.1 u.2=1

/-- A genuine primitive nonnegative axis/ray is primitive in the integral
lattice, so every parallel nonnegative vector is an integral multiple. -/
theorem primitive_parallel_scale (u v : Fiber.G)
    (up : Primitive u) (h : detN u v=0) :
    ∃ c : Nat, v.1=c*u.1 ∧ v.2=c*u.2 := by
  classical
  rcases u with ⟨a,b⟩
  rcases v with ⟨r,s⟩
  obtain ⟨x,y,e⟩ := nat_gcd_bezout a b
  change Nat.gcd a b=1 at up
  rw [up] at e
  change (1:Int)=x*(a:Int)+y*(b:Int) at e
  have cross : (a:Int)*s=(b:Int)*r := by simpa [detN,height,inc,sub_eq_zero] using h
  let k : Int := x*(r:Int)+y*(s:Int)
  have ra : (r:Int)=k*a := by
    calc
      (r:Int)=1*(r:Int) := by simp
      _ = (x*(a:Int)+y*(b:Int))*(r:Int) := by rw [← e]
      _ = x*((a:Int)*r)+y*((a:Int)*s) := by rw [cross]; ring
      _ = k*a := by simp [k]; ring
  have sb : (s:Int)=k*b := by
    calc
      (s:Int)=1*(s:Int) := by simp
      _ = (x*(a:Int)+y*(b:Int))*(s:Int) := by rw [← e]
      _ = x*((b:Int)*r)+y*((b:Int)*s) := by rw [←cross]; ring
      _ = k*b := by simp [k]; ring
  have ap : 0<a ∨ 0<b := by
    by_contra he
    have a0 : a=0 := by exact Nat.eq_zero_of_not_pos (fun h=>he (Or.inl h))
    have b0 : b=0 := by exact Nat.eq_zero_of_not_pos (fun h=>he (Or.inr h))
    simp [a0,b0] at up
  have kp : 0≤k := by
    by_contra neg
    rcases ap with ap|bp
    · have hh := Int.mul_neg_of_neg_of_pos (show k<0 by omega) (show 0<(a:Int) by omega)
      omega
    · have hh := Int.mul_neg_of_neg_of_pos (show k<0 by omega) (show 0<(b:Int) by omega)
      omega
  refine ⟨k.toNat,?_,?_⟩
  · exact Int.ofNat_inj.mp (by rw [Int.ofNat_mul,Int.toNat_of_nonneg kp]; exact ra)
  · exact Int.ofNat_inj.mp (by rw [Int.ofNat_mul,Int.toNat_of_nonneg kp]; exact sb)

noncomputable def regionVectors (G : Graph n) (S : Finset (Fin n)) : List Fiber.G :=
    selectedVectors G (fun _ p => ∀ x∈vertices p,x∈S)

theorem regionVectors_spec (G : Graph n) (S : Finset (Fin n)) (v : Fiber.G) :
    v∈regionVectors G S ↔ ∃ x p,CycleInside G S x p ∧ v=circleVector p := by
  simp only [regionVectors,selectedVectors_iff,CycleInside,and_assoc]

noncomputable def coeffs (G : Graph n) (S : Finset (Fin n)) (u : Fiber.G) : List Nat :=
    (regionVectors G S).map (fun v=>dirLen v / dirLen u)

noncomputable def directionPeriod (G : Graph n) (S : Finset (Fin n)) (u : Fiber.G) : Nat :=
    (coeffs G S u).foldr Nat.gcd 0

theorem dirLen_pos {u : Fiber.G} (up : Primitive u) : 0<dirLen u := by
  by_contra h
  have a : u.1=0 := by unfold dirLen at h; omega
  have b : u.2=0 := by unfold dirLen at h; omega
  simp [Primitive,a,b] at up

theorem coeff_real {G : Graph n} {S : Finset (Fin n)} {u : Fiber.G}
    (up : Primitive u) (all : ∀ v∈regionVectors G S, detN u v=0)
    {c : Nat} (hc : c∈coeffs G S u) :
    0<c ∧ c*dirLen u≤S.card ∧ scale c (inc u)∈Gamma G S := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  obtain ⟨d,e1,e2⟩ := primitive_parallel_scale u v up (all v hv)
  have dlen : dirLen v=d*dirLen u := by simp [dirLen,e1,e2,Nat.mul_add]
  have div : dirLen v/dirLen u=d := by
    rw [dlen,Nat.mul_div_cancel _ (dirLen_pos up)]
  obtain ⟨x,p,inside,eq⟩ := (regionVectors_spec _ _ _).mp hv
  have pl : 0<dirLen v := by
    rw [eq]
    have e := counts_length p
    have pos := inside.1.1
    simp [dirLen,circleVector]
    omega
  have size : dirLen v≤S.card := by
    rw [eq]
    simpa [dirLen,circleVector,counts_length] using cycle_inside_budget inside
  refine ⟨?_,?_,?_⟩
  · rw [div]
    by_contra h
    have z : d=0 := by omega
    rw [z,Nat.zero_mul] at dlen
    omega
  · rw [div,← dlen]; exact size
  · rw [div]
    have es : scale d (inc u)=inc v := by ext <;> simp [scale,inc,e1,e2,Int.ofNat_mul]
    rw [es,eq]
    exact cycle_mem_gamma inside

theorem gcd_dvd_mem (xs : List Nat) (a : Nat) (h : a∈xs) :
    xs.foldr Nat.gcd 0 ∣ a := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    change Nat.gcd b (xs.foldr Nat.gcd 0) ∣ a
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem direction_period_exact (Z : Graph n) (S : Finset (Fin n)) (u : Fiber.G)
    (up : Primitive u) (all : ∀ v∈regionVectors Z S, detN u v=0)
    (cyc : ∃ x p,CycleInside Z S x p) :
    0<directionPeriod Z S u ∧
    directionPeriod Z S u*dirLen u≤S.card ∧
    scale (directionPeriod Z S u) (inc u)∈Gamma Z S ∧
    ∀ v∈regionVectors Z S, directionPeriod Z S u*dirLen u ∣ dirLen v := by
  let xs := coeffs Z S u
  let T := directionPeriod Z S u
  obtain ⟨x,p,h⟩ := cyc
  have vmem : circleVector p∈regionVectors Z S := (regionVectors_spec _ _ _).mpr ⟨x,p,h,rfl⟩
  have amem : dirLen (circleVector p)/dirLen u∈xs := List.mem_map.mpr ⟨_,vmem,rfl⟩
  have aprops := coeff_real up all amem
  have div := gcd_dvd_mem xs _ amem
  change T ∣ dirLen (circleVector p)/dirLen u at div
  have tpos : 0<T := by
    by_contra neg
    have z : T=0 := by omega
    rw [z,zero_dvd_iff] at div
    omega
  have small := Nat.mul_le_mul_right (dirLen u) (Nat.le_of_dvd aprops.1 div)
  have inGamma : scale T (inc u)∈Gamma Z S := by
    let P := fun c : Int => scale c (inc u)∈Gamma Z S
    apply same_direction_gcd_closed P
    · change scale 0 (inc u)∈Gamma Z S
      have e : scale 0 (inc u)=0 := by ext <;> simp [scale]
      rw [e]; exact (Gamma Z S).zero_mem
    · intro a b k l ha hb
      have h := (Gamma Z S).add_mem ((Gamma Z S).zsmul_mem ha k) ((Gamma Z S).zsmul_mem hb l)
      have e : k • scale a (inc u)+l • scale b (inc u) = scale (k*a+l*b) (inc u) := by
        ext <;> simp [scale,zsmul_eq_mul] <;> ring
      rwa [e] at h
    · intro c hc
      exact (coeff_real up all hc).2.2
  refine ⟨tpos,small.trans aprops.2.1,inGamma,?_⟩
  intro v hv
  obtain ⟨c,e1,e2⟩ := primitive_parallel_scale u v up (all v hv)
  have dlen : dirLen v=c*dirLen u := by simp [dirLen,e1,e2,Nat.mul_add]
  have div' : dirLen v/dirLen u∈xs := List.mem_map.mpr ⟨_,hv,rfl⟩
  rw [dlen,Nat.mul_div_cancel _ (dirLen_pos up)] at div'
  rw [dlen]
  exact Nat.mul_dvd_mul (gcd_dvd_mem xs _ div') (dvd_refl _)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.closed_gamma_eq
#print axioms ILR.G2Jan01.W1.subgraph_gamma
#print axioms ILR.G2Jan01.W1.primitive_parallel_scale
#print axioms ILR.G2Jan01.W1.direction_period_exact
