import G2Jan01K2TruePumping

/-!
W1c's finite prefix-pigeonhole step. The first theorem exposes the exact
finite residue code and makes no claim about a quotient not yet put in Fin d.
The second specializes the argument to its one-ray modulus code.
-/
namespace ILR.G2Jan01

theorem two_prefix_codes_equal (f : Fin (d+1) → Fin d) :
    ∃ i j : Fin (d+1), i.val<j.val ∧ f i=f j := by
  apply Classical.byContradiction
  intro hn
  have hnd : (List.ofFn f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have hi' : i<d+1 := by simpa using hi
    have hj' : j<d+1 := by simpa using hj
    exact hn ⟨⟨i,hi'⟩,⟨j,hj'⟩,hij,by
      rw [List.getElem_ofFn hi,List.getElem_ofFn hj] at eq
      exact eq⟩
  have len := nodup_length_le_fin hnd
  simp only [List.length_ofFn] at len
  omega

theorem finite_quotient_prefix_repeat (f : Nat → α) (code : α → Fin d) (equiv : α → α → Prop)
    (faithful : ∀ x y, code x=code y → equiv x y) :
    ∃ i j : Nat, i<j ∧ j≤d ∧ equiv (f i) (f j) := by
  obtain ⟨i,j,ij,eq⟩ := two_prefix_codes_equal (fun i => code (f i.val))
  exact ⟨i.val,j.val,ij,by have := j.isLt; omega,faithful _ _ eq⟩

private theorem sum_append_nat (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

/-- In any d consecutive entries, the one-ray residue code has a nonempty
contiguous block of length at most d whose sum is an exact d multiple. -/
theorem one_ray_prefix_block (d : Nat) (hD : 0<d) (xs : List Nat) (enough : d≤xs.length) :
    ∃ i j : Nat, i<j ∧ j≤d ∧
      0<((xs.take j).drop i).length ∧ ((xs.take j).drop i).length≤d ∧
      (d:Int) ∣ (((xs.take j).drop i).sum:Nat) := by
  let prefixSum (i : Nat) : Int := (xs.take i).sum
  let code (x : Int) : Fin d :=
    ⟨(x % (d:Int)).toNat, by
      have nonneg := Int.emod_nonneg x (by omega : (d:Int)≠0)
      have less := Int.emod_lt_of_pos x (by omega : 0<(d:Int))
      have eq := Int.toNat_of_nonneg nonneg
      omega⟩
  have faithful : ∀ x y, code x=code y → x % (d:Int) = y % (d:Int) := by
    intro x y h
    have eq := congrArg Fin.val h
    change (x % (d:Int)).toNat=(y % (d:Int)).toNat at eq
    have ex := Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (d:Int)≠0))
    have ey := Int.toNat_of_nonneg (Int.emod_nonneg y (by omega : (d:Int)≠0))
    omega
  obtain ⟨i,j,ij,jd,e⟩ :=
    finite_quotient_prefix_repeat prefixSum code (fun x y => x % (d:Int) = y % (d:Int)) faithful
  have eq : xs.take i ++ (xs.take j).drop i = xs.take j := by
    have p := List.take_append_drop i (xs.take j)
    rwa [List.take_take,Nat.min_eq_left (show i≤j by omega)] at p
  have sums := congrArg List.sum eq
  rw [sum_append_nat] at sums
  have intDiff : prefixSum j - prefixSum i = (((xs.take j).drop i).sum : Nat) := by
    dsimp [prefixSum]
    omega
  have same := (Int.emod_eq_emod_iff_emod_sub_eq_zero (m:=prefixSum j)
    (k:=prefixSum i) (n:=(d:Int))).mp e.symm
  rw [intDiff] at same
  have lj := List.length_take_of_le (l:=xs) (show j≤xs.length by omega)
  have length : ((xs.take j).drop i).length=j-i := by
    simp [lj]
  exact ⟨i,j,ij,jd,by omega,by omega,Int.dvd_of_emod_eq_zero same⟩

end ILR.G2Jan01

#print axioms ILR.G2Jan01.two_prefix_codes_equal
#print axioms ILR.G2Jan01.finite_quotient_prefix_repeat
#print axioms ILR.G2Jan01.one_ray_prefix_block
