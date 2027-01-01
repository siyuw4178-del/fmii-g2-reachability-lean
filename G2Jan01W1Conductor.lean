import G2Jan01W1RootGCD
import UnaryRoutePeriodV2

namespace ILR.G2Jan01.W1
open Fiber

def Generated (xs : List Nat) (t : Nat) : Prop :=
  ∃ ys : List Nat, (∀ x∈ys,x∈xs) ∧ ys.sum=t

def ModGenerated (xs : List Nat) (a : Nat) (t : Int) : Prop :=
  ∃ ys : List Nat, (∀ x∈ys,x∈xs) ∧ (ys.sum:Int)%(a:Int)=t%(a:Int)

theorem modGen_zero (xs : List Nat) (a : Nat) : ModGenerated xs a 0 :=
  ⟨[],by simp,by simp⟩

theorem modGen_add {xs : List Nat} {a : Nat} {x y : Int}
    (hx : ModGenerated xs a x) (hy : ModGenerated xs a y) :
    ModGenerated xs a (x+y) := by
  obtain ⟨A,hA,eA⟩ := hx
  obtain ⟨B,hB,eB⟩ := hy
  refine ⟨A++B,?_,?_⟩
  · intro z h
    rcases List.mem_append.mp h with h|h
    · exact hA z h
    · exact hB z h
  · rw [List.sum_append,Int.ofNat_add,Int.add_emod,eA,eB,←Int.add_emod]

theorem modGen_nsmul {xs : List Nat} {a : Nat} {x : Int} (h : ModGenerated xs a x)
    (k : Nat) : ModGenerated xs a ((k:Int)*x) := by
  induction k with
  | zero => simp only [Int.ofNat_zero,Int.zero_mul]; exact modGen_zero _ _
  | succ k ih =>
    rw [Int.ofNat_succ,Int.add_mul,Int.one_mul]
    exact modGen_add ih h

theorem modGen_zsmul {xs : List Nat} {a : Nat} {x : Int}
    (ap : 0<a) (h : ModGenerated xs a x) (k : Int) :
    ModGenerated xs a (k*x) := by
  let m := (k%(a:Int)).toNat
  have mEq : (m:Int)=k%(a:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨ys,mem,eq⟩ := modGen_nsmul h m
  refine ⟨ys,mem,?_⟩
  rw [eq,mEq,Int.mul_emod (k%(a:Int)),Int.emod_emod,←Int.mul_emod]

theorem gcd_mod_generated (xs : List Nat) (a : Nat) (ap : 0<a) :
    ModGenerated xs a (xs.foldr Nat.gcd 0 : Nat) := by
  apply same_direction_gcd_closed (ModGenerated xs a)
  · exact modGen_zero _ _
  · intro x y k l hx hy
    exact modGen_add (modGen_zsmul ap hx k) (modGen_zsmul ap hy l)
  · intro x hx
    exact ⟨[x],by simpa using hx,by simp⟩

def ResidueEdge (xs : List Nat) (a : Nat) (x y : Fin a) : Prop :=
  ∃ b∈xs, y.val=(x.val+b)%a

def atResidue (a : Nat) (ap : 0<a) (v : Nat) : Fin a :=
  ⟨v%a,Nat.mod_lt _ ap⟩

theorem residue_from_list (xs ys : List Nat) {a : Nat} (ap : 0<a)
    (mem : ∀ b∈ys,b∈xs) (start : Nat) :
    UPV2.Walk (ResidueEdge xs a) (atResidue a ap start) ys.length
      (atResidue a ap (start+ys.sum)) := by
  induction ys generalizing start with
  | nil => simpa using (UPV2.Walk.init : UPV2.Walk (ResidueEdge xs a) (atResidue a ap start) 0 (atResidue a ap start))
  | cons b ys ih =>
    have one : UPV2.Walk (ResidueEdge xs a) (atResidue a ap start) 1
        (atResidue a ap (start+b)) := by
      refine .step .init ⟨b,mem b (by simp),?_⟩
      change (start+b)%a=(start%a+b)%a
      rw [Nat.mod_add_mod]
    have rest := ih (fun x hx=>mem x (List.mem_cons_of_mem _ hx)) (start+b)
    have res := one.join rest
    simpa only [List.length_cons,List.sum_cons,Nat.add_assoc,Nat.add_comm 1] using res

theorem residue_to_list (xs : List Nat) {a : Nat}
    {x y : Fin a} {k : Nat} (w : UPV2.Walk (ResidueEdge xs a) x k y) :
    ∃ ys : List Nat, ys.length=k ∧ (∀ b∈ys,b∈xs) ∧ y.val=(x.val+ys.sum)%a := by
  induction w with
  | init => exact ⟨[],rfl,by simp,by simp [Nat.mod_eq_of_lt x.isLt]⟩
  | @step k v z h edge ih =>
    obtain ⟨ys,hl,mem,eq⟩ := ih
    obtain ⟨b,hb,ze⟩ := edge
    refine ⟨ys++[b],by simp [hl],?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact mem t h
      · simpa using (List.mem_singleton.mp h) ▸ hb
    · rw [ze,eq,Nat.mod_add_mod,List.sum_append,List.sum_singleton,Nat.add_assoc]

theorem sum_bound_by_members (ys : List Nat) (B : Nat) (h : ∀ a∈ys,a≤B) :
    ys.sum≤ys.length*B := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have ih' := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    have ha := h a (by simp)
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Residue shortening of the true positive generators, not merely an
abstract Bezout coefficient bound. The finite residue walk has ≤a−1
edges and every edge names an actual member of the given length list. -/
theorem short_generated_residue {xs : List Nat} {a B t : Nat}
    (ap : 0<a) (bound : ∀ b∈xs,b≤B) (h : ModGenerated xs a t) :
    ∃ ys : List Nat, (∀ b∈ys,b∈xs) ∧ ys.sum%a=t%a ∧ ys.sum≤(a-1)*B := by
  obtain ⟨zs,mem,eq⟩ := h
  have eN : zs.sum%a=t%a := by
    exact Int.ofNat_inj.mp (by simpa only [Int.ofNat_emod] using eq)
  have w := residue_from_list xs zs ap mem 0
  have w' : UPV2.Walk (ResidueEdge xs a) (atResidue a ap 0) zs.length
      (atResidue a ap t) := by
    have e : atResidue a ap (0+zs.sum)=atResidue a ap t := Fin.ext (by simp [atResidue,eN])
    rwa [e] at w
  obtain ⟨k,_,small,_,rw⟩ := UPV2.shortModulo (List.finRange a) (fun x=>by simp [List.finRange])
    (p:=1) (by decide) w'
  have kSmall : k≤a-1 := by simp at small; omega
  obtain ⟨ys,len,sub,eq⟩ := residue_to_list xs rw
  have eq' : ys.sum%a=t%a := by simpa [atResidue] using eq.symm
  have sb := sum_bound_by_members ys B (fun b h=>bound b (sub b h))
  rw [len] at sb
  exact ⟨ys,sub,eq',sb.trans (Nat.mul_le_mul_right _ kSmall)⟩

/-- The O(B²) simultaneous conductor for a finite bank of genuine positive
loop lengths bounded by B. The proof permits a reusable residue
representative shared by every visited component. -/
theorem bank_conductor {xs : List Nat} {a B t : Nat}
    (memA : a∈xs) (ap : 0<a) (bound : ∀ b∈xs,b≤B)
    (div : xs.foldr Nat.gcd 0∣t) (large : B*B≤t) :
    Generated xs t := by
  obtain ⟨m,eq⟩ := div
  have mod : ModGenerated xs a t := by
    rw [eq,Int.ofNat_mul,Int.mul_comm]
    exact modGen_nsmul (gcd_mod_generated xs a ap) m
  obtain ⟨ys,mem,eqm,small⟩ := short_generated_residue ap bound mod
  have ab := bound a memA
  have small' : ys.sum≤t := small.trans ((Nat.mul_le_mul_right B (show a-1≤B by omega)).trans large)
  obtain ⟨k,eqk⟩ := UPV2.enlargeSameResidue small' eqm
  refine ⟨ys++List.replicate k a,?_,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact mem b h
    · have eq := (List.mem_replicate.mp h).2
      rwa [eq]
  · simp [List.sum_append,List.sum_replicate,eqk,Nat.mul_comm]

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.bank_conductor
#print axioms ILR.G2Jan01.W1.short_generated_residue
