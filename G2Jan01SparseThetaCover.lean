import G2Jan01SparseIntervals

/-!
Exact arithmetic for the shared-red-edge theta's rotated labels and selected
boundary shifts. In paper §2 the labels come from actual prefix phases of
R^a B and R B^b R^(r-1). This module checks the integer residue result and
one-step input phase realization, not the graph-prefix bijection or CRT graph.
-/
namespace G2Jan01.Sparse

structure ThetaShape (a b r : Int) : Prop where
  a2 : 2 ≤ a
  b4 : 4 ≤ b
  r1 : 1 ≤ r
  ra : r ≤ a-2

def thetaMod (a b r : Int) : Int := b*a-r

def thetaLabel (a b r y : Int) : Prop :=
  (0 ≤ y ∧ y < a+r) ∨ ∃ k : Int, 2 ≤ k ∧ k ≤ b-1 ∧ y = k*a-1

def redBoundary (a b r x : Int) : Prop :=
  x = a+r ∨ ∃ k : Int, 2 ≤ k ∧ k ≤ b-1 ∧ x = k*a

def thetaBoundary (a b r x : Int) : Prop :=
  redBoundary a b r x ∨ x = thetaMod a b r-1

private theorem big_mod (h : ThetaShape a b r) : 4*a-r ≤ thetaMod a b r := by
  unfold thetaMod
  have t := Int.mul_le_mul_of_nonneg_right h.b4 (by have := h.a2; omega : 0 ≤ a)
  omega

private theorem small_multiple {a b k : Int} (apos : 0 ≤ a) (hk : k ≤ b-1) :
    k*a ≤ b*a-a := by
  have t := Int.mul_le_mul_of_nonneg_right hk apos
  rw [Int.sub_mul,Int.one_mul] at t
  exact t

private theorem large_multiple {a k : Int} (apos : 0 ≤ a) (hk : 2 ≤ k) :
    2*a ≤ k*a := Int.mul_le_mul_of_nonneg_right hk apos

theorem modulus_pos (h : ThetaShape a b r) : 0 < thetaMod a b r := by
  have e := big_mod h
  have := h.a2
  have := h.ra
  omega

theorem label_bounds (h : ThetaShape a b r) (hs : thetaLabel a b r y) :
    0 ≤ y ∧ y < thetaMod a b r := by
  have ap : 0 ≤ a := by have := h.a2; omega
  have lm := big_mod h
  have ha := h.a2
  have hr := h.ra
  rcases hs with ⟨hz,hw⟩ | ⟨k,hk,hbk,e⟩
  · omega
  · have up := small_multiple ap hbk
    have lo := large_multiple ap hk
    unfold thetaMod
    omega

theorem boundary_bounds (h : ThetaShape a b r) (hs : thetaBoundary a b r x) :
    0 ≤ x ∧ x < thetaMod a b r := by
  have ap : 0 ≤ a := by have := h.a2; omega
  have lm := big_mod h
  have ha := h.a2
  have hr := h.ra
  have hp := h.r1
  rcases hs with (e | ⟨k,hk,hbk,e⟩) | e
  · omega
  · have up := small_multiple ap hbk
    have lo := large_multiple ap hk
    unfold thetaMod
    omega
  · omega

theorem boundary_disjoint (h : ThetaShape a b r) (hx : thetaBoundary a b r x) :
    ¬ thetaLabel a b r x := by
  intro hy
  have ap : 0 ≤ a := by have := h.a2; omega
  have ha := h.a2
  have hr := h.ra
  have lmod := big_mod h
  rcases hx with (e | ⟨k,k2,kb,e⟩) | e
  · rcases hy with ⟨_,hxu⟩ | ⟨l,l2,lb,ee⟩
    · omega
    · have big := large_multiple ap l2
      omega
  · rcases hy with ⟨_,hxu⟩ | ⟨l,l2,lb,ee⟩
    · have big := large_multiple ap k2
      omega
    · by_cases hkl : l ≤ k
      · have le := Int.mul_le_mul_of_nonneg_right hkl ap
        omega
      · have le := small_multiple ap (by omega : k≤l-1)
        omega
  · rcases hy with ⟨_,hxu⟩ | ⟨l,l2,lb,ee⟩
    · omega
    · have up := small_multiple ap lb
      unfold thetaMod at e
      omega

theorem red_boundary_source (h : ThetaShape a b r) (hx : redBoundary a b r x) :
    thetaLabel a b r (x-1) := by
  rcases hx with e | ⟨k,hk,hb,e⟩
  · have := h.a2
    have := h.r1
    exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨k,hk,hb,by omega⟩

theorem blue_boundary_source (h : ThetaShape a b r) :
    thetaLabel a b r (a-1) ∧ ((a-1)-a) % thetaMod a b r = thetaMod a b r - 1 := by
  have hp := modulus_pos h
  have := h.a2
  have := h.r1
  constructor
  · exact Or.inl ⟨by omega,by omega⟩
  · have hneg : (a-1)-a = -1 := by omega
    rw [hneg]
    calc
      (-1) % thetaMod a b r = (-1 + thetaMod a b r) % thetaMod a b r := Int.emod_eq_add_self_emod
      _ = thetaMod a b r-1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega

/-- The signed part of the intervals is paid by one of the actual selected
red-boundary labels. The ceiling choice is performed with exact Euclidean
division; no real-valued ceiling oracle is assumed. -/
theorem negative_interval_rep (h : ThetaShape a b r) {d : Int}
    (lo : -(b*a-a) ≤ d) (hi : d < 0) :
    ∃ x y, redBoundary a b r x ∧ (0≤y ∧ y<a+r) ∧ y-x=d := by
  have ha := h.a2
  have hr := h.r1
  let w := -d
  have wp : 0 < w := by omega
  have wa : w ≤ b*a-a := by omega
  by_cases short : w ≤ a+r
  · exact ⟨a+r, a+r-w, Or.inl rfl,⟨by omega,by omega⟩,by omega⟩
  · let j := (w-1)/a
    let rem := (w-1)%a
    have er : rem + a*j = w-1 := Int.emod_add_ediv (w-1) a
    have r0 : 0≤rem := Int.emod_nonneg _ (by omega)
    have rh : rem<a := Int.emod_lt_of_pos _ (by omega)
    let k := j+1
    have base : k*a = a*j+a := by
      simp only [k,Int.add_mul,Int.one_mul]
      rw [Int.mul_comm j a]
    have wk : w≤k*a := by omega
    have small : k*a-w < a := by omega
    have k2 : 2≤k := by
      by_cases h2 : 2≤k
      · exact h2
      · have le : k*a≤1*a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        simp only [Int.one_mul] at le
        omega
    have kb : k≤b-1 := by
      by_cases h1 : k≤b-1
      · exact h1
      · have le : b*a≤k*a:=Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    exact ⟨k*a,k*a-w,Or.inr ⟨k,k2,kb,rfl⟩,⟨by omega,by omega⟩,by omega⟩

/-- Exact nonzero residue coverage for the stated theta S and X, with
least representatives. In particular it is an equality, not only density. -/
theorem theta_difference_cover (h : ThetaShape a b r) (v : Int)
    (v0 : 0≤v) (vq : v<thetaMod a b r) :
    (∃ x y, thetaBoundary a b r x ∧ thetaLabel a b r y ∧
      (y-x) % thetaMod a b r = v) ↔ v ≠ 0 := by
  constructor
  · rintro ⟨x,y,hx,hy,hEq⟩ hz
    have xb := boundary_bounds h hx
    have yb := label_bounds h hy
    have t : (y-x) % thetaMod a b r = 0 := hEq.trans hz
    have same := (Int.emod_eq_emod_iff_emod_sub_eq_zero (m := y) (k := x) (n := thetaMod a b r)).mpr t
    rw [Int.emod_eq_of_lt yb.1 yb.2,Int.emod_eq_of_lt xb.1 xb.2] at same
    exact boundary_disjoint h hx (same ▸ hy)
  · intro nonzero
    have ha := h.a2
    have hr := h.ra
    have rpos := h.r1
    have smallA : b*a-a<thetaMod a b r := by unfold thetaMod; omega
    have smallB : a+r<thetaMod a b r := by have e := big_mod h; omega
    have total : thetaMod a b r≤(b*a-a)+(a+r)+1 := by unfold thetaMod; omega
    obtain ⟨d,hd,dh⟩ := (signed_interval_cover_iff _ _ _ v smallA smallB total v0 vq).mpr nonzero
    rcases hd with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · obtain ⟨x,y,hx,hy,e⟩ := negative_interval_rep h lo hi
      exact ⟨x,y,Or.inl hx,Or.inl hy,e ▸ dh⟩
    · refine ⟨thetaMod a b r-1,d-1,Or.inr rfl,Or.inl ⟨by omega,by omega⟩,?_⟩
      have eq : d-1-(thetaMod a b r-1) = d-thetaMod a b r := by omega
      rw [eq,Int.emod_sub_cancel]
      exact dh

end G2Jan01.Sparse

#print axioms G2Jan01.Sparse.modulus_pos
#print axioms G2Jan01.Sparse.label_bounds
#print axioms G2Jan01.Sparse.boundary_bounds
#print axioms G2Jan01.Sparse.boundary_disjoint
#print axioms G2Jan01.Sparse.red_boundary_source
#print axioms G2Jan01.Sparse.blue_boundary_source
#print axioms G2Jan01.Sparse.negative_interval_rep
#print axioms G2Jan01.Sparse.theta_difference_cover
