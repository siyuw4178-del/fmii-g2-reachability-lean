import Lean

/-!
Independent arithmetic cross-check of W2 §1. The proof does not replace the
paper's ear extraction or the implication from lattice index to divisibility.
It verifies and slightly simplifies the quantitative determinant step: the
two products each use at most the combined lengths of the three real pieces,
because the shared piece's two coordinates are charged separately.
-/
namespace ILR.G2Jan01

private theorem product_square_bound (x y : Nat) : (x*y)*4≤(x+y)*(x+y) := by
  have aux : ∀ a b : Nat, (a*(a+b))*4≤(a+(a+b))*(a+(a+b)) := by
    intro a b
    simp only [Nat.mul_add,Nat.add_mul]
    rw [Nat.mul_comm b a]
    omega
  by_cases le : x≤y
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
    rw [h]
    exact aux x k
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show y≤x by omega)
    rw [Nat.mul_comm x y,Nat.add_comm x y,h]
    exact aux y k

private theorem xy_budget (x y S : Nat) (h : x+y≤S) : x*y ≤ S*S/4 := by
  have eq := product_square_bound x y
  have mon := Nat.mul_le_mul h h
  exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (Nat.le_trans eq mon)

private theorem abs_sub_le_of_bounds (x y B : Nat) (hx : x≤B) (hy : y≤B) :
    Int.natAbs ((x:Int)-y)≤B := by
  by_cases he : y≤x
  · have ap := Int.natAbs_of_nonneg (show (0:Int)≤(x:Int)-y by omega)
    omega
  · have ap := Int.natAbs_of_nonneg (show (0:Int)≤-((x:Int)-y) by omega)
    rw [Int.natAbs_neg] at ap
    omega

/-- For vectors A,B,E of three state-path pieces, A+B and E+B are the
two closed walks with common return piece B. Each product in the 2×2
determinant satisfies the claimed budget independently. -/
theorem three_path_piece_det_floor (aR aB bR bB eR eB s : Nat)
    (budget : aR+aB+bR+bB+eR+eB ≤ s+1) :
    Int.natAbs ((((aR+bR)*(eB+bB) : Nat):Int)-
      (((aB+bB)*(eR+bR) : Nat):Int)) ≤ (s+1)*(s+1)/4 := by
  have left : aR+bR+(eB+bB)≤s+1 := by omega
  have right : aB+bB+(eR+bR)≤s+1 := by omega
  exact abs_sub_le_of_bounds _ _ _ (xy_budget _ _ _ left) (xy_budget _ _ _ right)

/-- The exact paper bound for a nonzero determinant witness, if the SCC
index divides this determinant. The divisibility is explicit here, and not
claimed to follow without the genuine cycle lattice theorem. -/
theorem scc_delta_le_of_ear_witness (aR aB bR bB eR eB s delta : Nat)
    (budget : aR+aB+bR+bB+eR+eB ≤ s+1)
    (neq : (aR+bR)*(eB+bB) ≠ (aB+bB)*(eR+bR))
    (divides : delta ∣ Int.natAbs ((((aR+bR)*(eB+bB) : Nat):Int)-
      (((aB+bB)*(eR+bR) : Nat):Int))) : delta≤(s+1)*(s+1)/4 := by
  have natpos : 0 < Int.natAbs ((((aR+bR)*(eB+bB) : Nat):Int)-
      (((aB+bB)*(eR+bR) : Nat):Int)) := by
    apply Int.natAbs_pos.mpr
    omega
  exact Nat.le_trans (Nat.le_of_dvd natpos divides)
    (three_path_piece_det_floor aR aB bR bB eR eB s budget)

end ILR.G2Jan01

#print axioms ILR.G2Jan01.three_path_piece_det_floor
#print axioms ILR.G2Jan01.scc_delta_le_of_ear_witness
