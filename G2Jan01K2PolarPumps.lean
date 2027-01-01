import G2Jan01K2FiberGeometry
import G2Jan01K2GuardedCompetition

/-! W2/W2b's common actual-cycle pumps. The determinant multiplier is
applied to the actual generator vectors, not an abstract period. This
also verifies iterated modular compression of a scalar-weighted list
of actual circle instances. -/
namespace ILR.G2Jan01.Fiber

theorem common_two_ray_multiple (a b c : G) (n : Nat)
    (pos : 0<detN b c) (hb : b.1+b.2≤n) (hc : c.1+c.2≤n)
    (inB : 0≤detN b a) (inC : 0≤detN a c) :
    ∃ e k l : Nat, 0<e ∧ e≤n*n ∧
      e*a.1=k*b.1+l*c.1 ∧ e*a.2=k*b.2+l*c.2 := by
  let E := detN b c
  let K := detN a c
  let L := detN b a
  have en : 0≤E := by omega
  have kp : 0≤K := inC
  have lp : 0≤L := inB
  have ee : (E.toNat:Int)=E := Int.toNat_of_nonneg en
  have kk : (K.toNat:Int)=K := Int.toNat_of_nonneg kp
  have ll : (L.toNat:Int)=L := Int.toNat_of_nonneg lp
  have eb : E.toNat≤n*n := by
    have v := det_fee_le_sq b c n pos hb hc
    have vv := Int.natAbs_of_nonneg en
    change (E.natAbs:Int)=E at vv
    omega
  refine ⟨E.toNat,K.toNat,L.toNat,by omega,eb,Int.ofNat_inj.mp ?_,Int.ofNat_inj.mp ?_⟩
  · simp only [Int.ofNat_add,Int.ofNat_mul]
    rw [ee,kk,ll]
    simp only [E,K,L,detN,height,inc,
      Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  · simp only [Int.ofNat_add,Int.ofNat_mul]
    rw [ee,kk,ll]
    simp only [E,K,L,detN,height,inc,
      Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem common_parallel_multiple (a b : G) (n : Nat)
    (bp : 0<b.1+b.2) (bn : b.1+b.2≤n) (parallel : detN a b=0) :
    ∃ e k : Nat, 0<e ∧ e≤n ∧ e*a.1=k*b.1 ∧ e*a.2=k*b.2 := by
  simp only [detN,height,inc] at parallel
  by_cases hp : 0<b.1
  · refine ⟨b.1,a.1,hp,by omega, Nat.mul_comm _ _,Int.ofNat_inj.mp ?_⟩
    simp only [Int.ofNat_mul]
    rw [Int.mul_comm (b.1:Int) (a.2:Int)]
    omega
  · refine ⟨b.2,a.2,by omega,by omega,Int.ofNat_inj.mp ?_,Nat.mul_comm _ _⟩
    simp only [Int.ofNat_mul]
    rw [Int.mul_comm (b.2:Int) (a.1:Int)]
    omega

/-- Sum of scalar weights, e.g. true circle multiplicities in one primitive
direction. No identity of circle instances is lost by the modular test. -/
def weights (f : α→Nat) (xs : List α) : Nat := (xs.map f).sum

private theorem weight_append (f : α→Nat) (as bs : List α) :
    weights f (as++bs)=weights f as+weights f bs := by
  induction as with
  | nil => simp [weights]
  | cons a as ih => simp [weights,List.sum_cons] at ih ⊢; omega

/-- Iterated exact scalar compression; the remaining and deleted lists
together are a permutation of the original true circle instances. -/
theorem parallel_instance_compress (M : Nat) (Mp : 0<M) (f : α→Nat) (xs : List α) :
    ∃ keep del : List α, keep.length<M ∧ List.Perm (keep++del) xs ∧
      weights f xs=weights f keep+weights f del ∧ (M:Int)∣(weights f del:Int) := by
  have all : ∀ n, ∀ xs : List α, xs.length=n →
    ∃ keep del : List α, keep.length<M ∧ List.Perm (keep++del) xs ∧
      weights f xs=weights f keep+weights f del ∧ (M:Int)∣(weights f del:Int) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ex
      by_cases small : xs.length<M
      · exact ⟨xs,[],small,by simp,by simp [weights],by simp [weights]⟩
      · have enough : M≤(xs.map f).length := by rw [List.length_map]; omega
        obtain ⟨i,j,ij,jM,blockPos,blockSize,div⟩ := one_ray_prefix_block M Mp (xs.map f) enough
        let block := (xs.take j).drop i
        let ret := xs.take i++xs.drop j
        have jl : j≤xs.length := by omega
        have il : i≤xs.length := by omega
        have short : ret.length<n := by
          rw [show ret=xs.take i++xs.drop j from rfl,List.length_append,
            List.length_take_of_le il,List.length_drop]
          omega
        obtain ⟨keep,del,kM,perm,wEq,wDiv⟩ := ih ret.length short ret rfl
        have bDiv : (M:Int)∣(weights f block:Int) := by
          simpa [block,weights,List.map_drop,List.map_take] using div
        have split : xs.take i++block++xs.drop j=xs := by
          have eq := List.take_append_drop i (xs.take j)
          rw [List.take_take,Nat.min_eq_left (show i≤j by omega)] at eq
          change xs.take i++block=xs.take j at eq
          rw [eq,List.take_append_drop]
        have mm : weights f xs=weights f ret+weights f block := by
          conv => lhs; rw [←split,weight_append,weight_append]
          simp only [ret,weight_append]
          omega
        have pp : List.Perm (ret++block) xs := by
          rw [←split,show ret=xs.take i++xs.drop j from rfl,List.append_assoc,List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        refine ⟨keep,del++block,kM,?_,?_,?_⟩
        · rw [←List.append_assoc]
          exact (perm.append_right _).trans pp
        · rw [weight_append,mm,wEq]
          omega
        · rw [weight_append,Int.ofNat_add]
          exact Int.dvd_add wDiv bDiv
  exact all xs.length xs rfl

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.common_two_ray_multiple
#print axioms ILR.G2Jan01.Fiber.common_parallel_multiple
#print axioms ILR.G2Jan01.Fiber.parallel_instance_compress
