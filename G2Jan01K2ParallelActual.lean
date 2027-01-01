import G2Jan01K2SkeletonSpan
import G2Jan01K2ExtremeCost

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

def pivot (a v : Fiber.G) : Nat := if 0<a.1 then v.1 else v.2

theorem pivot_pos (a : Fiber.G) (ap : 0<a.1+a.2) : 0<pivot a a := by
  unfold pivot
  split <;> omega

theorem pivot_le (a : Fiber.G) : pivot a a≤a.1+a.2 := by
  unfold pivot
  split <;> omega

theorem pivot_mass {G : Graph n} (a : Fiber.G) (cs : List (Circle G)) :
    weights (fun C=>pivot a (circleVector C.trace)) cs=pivot a (rSum cs,bSum cs) := by
  induction cs with
  | nil => simp [weights,pivot,rSum,bSum]
  | cons c cs ih =>
    by_cases h : 0<a.1
    · simp [weights,pivot,h,rSum,bSum,circleVector,List.sum_cons] at ih ⊢
    · simp [weights,pivot,h,rSum,bSum,circleVector,List.sum_cons] at ih ⊢

theorem parallel_family_height {G : Graph n} (a : Fiber.G) (cs : List (Circle G))
    (par : ∀ C∈cs, detN a (circleVector C.trace)=0) :
    detN a (rSum cs,bSum cs)=0 := by
  induction cs with
  | nil => simp [detN,height,inc,rSum,bSum]
  | cons c cs ih =>
    have one := par c (by simp)
    have two := ih (fun d hd => par d (List.mem_cons_of_mem _ hd))
    simp only [detN,height,inc,circleVector,rSum,bSum,List.map_cons,List.sum_cons,Int.ofNat_add,Int.mul_add] at one two ⊢
    omega

/-- An exact positive pivot-coordinate multiple of an actual nonzero vector,
combined with exact integral collinearity, determines both coordinates. -/
theorem parallel_pivot_vector (a v : Fiber.G) (k : Nat) (ap : 0<a.1+a.2)
    (par : detN a v=0) (eq : pivot a v=k*pivot a a) :
    v.1=k*a.1 ∧ v.2=k*a.2 := by
  by_cases h : 0<a.1
  · have r : v.1=k*a.1 := by simpa [pivot,h] using eq
    refine ⟨r,Int.ofNat_inj.mp ?_⟩
    simp only [detN,height,inc] at par
    rw [r,Int.ofNat_mul] at par
    simp only [Int.ofNat_mul]
    have h' : (a.1:Int)*((v.2:Int)-(k:Int)*a.2)=0 := by
      rw [Int.mul_sub]
      have e : (a.1:Int)*((k:Int)*a.2)=(a.2:Int)*((k:Int)*a.1) := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      rw [e]
      omega
    rcases Int.mul_eq_zero.mp h' with bad|good
    · omega
    · omega
  · have ar : a.1=0 := by omega
    have b : v.2=k*a.2 := by simpa [pivot,h] using eq
    simp only [detN,height,inc,ar,Int.ofNat_zero,Int.zero_mul,Int.zero_sub] at par
    have vr : v.1=0 := by
      have e : (a.2:Int)*(v.1:Int)=0 := by omega
      rcases Int.mul_eq_zero.mp e with x|x <;> omega
    exact ⟨by simp [vr,ar],b⟩

/-- Parallel true instances can be discarded in a whole chosen batch of
the reference circle. Original instance identity is kept by Perm. -/
theorem actual_parallel_instance_compress {G : Graph n} (a : Fiber.G) (e : Nat)
    (ap : 0<a.1+a.2) (e0 : 0<e)
    (cs : List (Circle G)) (par : ∀ C∈cs, detN a (circleVector C.trace)=0) :
    ∃ keep del : List (Circle G), ∃ k : Nat,
       keep.length<e*pivot a a ∧ (keep++del).Perm cs ∧
       rSum del=k*e*a.1 ∧ bSum del=k*e*a.2 := by
  let M := e*pivot a a
  have M0 : 0<M := Nat.mul_pos e0 (pivot_pos a ap)
  obtain ⟨keep,del,short,perm,_,div⟩ := parallel_instance_compress M M0
    (fun C=>pivot a (circleVector C.trace)) cs
  have dpar : ∀ C∈del, detN a (circleVector C.trace)=0 := by
    intro C h
    exact par C ((perm.mem_iff).mp (List.mem_append.mpr (Or.inr h)))
  have eq := pivot_mass a del
  rw [eq] at div
  obtain ⟨l,hl⟩ := div
  have l0 : 0≤l := by
    by_cases h : 0≤l
    · exact h
    · have x := Int.mul_pos (show 0<(M:Int) by omega) (show 0< -l by omega)
      rw [Int.mul_neg] at x
      omega
  have h' : pivot a (rSum del,bSum del)=l.toNat*(e*pivot a a) := by
    apply Int.ofNat_inj.mp
    simp only [Int.ofNat_mul,Int.toNat_of_nonneg l0]
    change (pivot a (rSum del,bSum del):Int)=(M:Int)*l at hl
    change _=l*(M:Int)
    rw [Int.mul_comm l (M:Int),←hl]
  have h'' : pivot a (rSum del,bSum del)=(l.toNat*e)*pivot a a := by rw [Nat.mul_assoc]; exact h'
  obtain ⟨r,b⟩ := parallel_pivot_vector a (rSum del,bSum del) (l.toNat*e) ap (parallel_family_height a del dpar) h''
  exact ⟨keep,del,l.toNat,short,perm,r,b⟩

end ILR.G2Jan01
#print axioms ILR.G2Jan01.parallel_pivot_vector
#print axioms ILR.G2Jan01.actual_parallel_instance_compress
