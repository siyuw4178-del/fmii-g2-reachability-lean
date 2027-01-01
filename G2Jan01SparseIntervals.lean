import Lean

/-!
A fresh G2 sparse-topology arithmetic bridge. This module does not formalize
the input graph or show that its feeder realizes these shifts; only the
specified residue covering and nonzero exclusion are proved here.
-/

namespace G2Jan01.Sparse

/-- With both intervals shorter than one period, their union represents
exactly the nonzero elements by the positive least-residue convention. -/
theorem signed_interval_cover_iff (q A B r : Int)
    (hAq : A < q) (hBq : B < q)
    (width : q ≤ A + B + 1) (hr0 : 0 ≤ r) (hrq : r < q) :
    (∃ x : Int, ((-A ≤ x ∧ x < 0) ∨ (0 < x ∧ x ≤ B)) ∧ x % q = r) ↔ r ≠ 0 := by
  constructor
  · rintro ⟨x, hx, he⟩
    rcases hx with hn | hp
    · have ev : x % q = x + q := by
        calc
          x % q = (x + q) % q := Int.emod_eq_add_self_emod
          _ = x + q := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · have ev : x % q = x := Int.emod_eq_of_lt (by omega) (by omega)
      omega
  · intro h0
    by_cases h : r ≤ B
    · exact ⟨r, Or.inr ⟨by omega,h⟩,Int.emod_eq_of_lt hr0 hrq⟩
    · refine ⟨r - q, Or.inl ⟨by omega,by omega⟩,?_⟩
      rw [Int.emod_sub_cancel, Int.emod_eq_of_lt hr0 hrq]

end G2Jan01.Sparse

#print axioms G2Jan01.Sparse.signed_interval_cover_iff
