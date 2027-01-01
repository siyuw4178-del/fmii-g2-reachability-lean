import G2Jan01W1SectorTrim

namespace ILR.G2Jan01.W1
open Fiber
variable {n : Nat} {G : Graph n}

def additiveBound (n : Nat) : Nat :=
    max (singleThreshold n (deepThreshold n)) (2*n*sectorThreshold n (deepThreshold n))

noncomputable def uniformBound (n k : Nat) : ℝ :=
    ((2*(n:ℝ))/((2*k-1:Nat):ℝ))^(2*k-1)

theorem uniform_nonneg (n k : Nat) : 0≤uniformBound n k :=
    pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _

theorem actual_period_le_uniform (G : Graph n) (k : Nat) (pack : PackingBound G k)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (u : Fiber.G) (act : ActualDirection G u) :
    (Period G u:ℝ)≤uniformBound n k :=
  canonical_direction_uniform G u k act.1 pack act.2.2 subcritical

theorem additive_bound_poly (n : Nat) (np : 0<n) :
    additiveBound n≤18*n^5 := by
  have step (j : Nat) : n^j≤n^(j+1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_left (n^j) np
  have n1 : n≤n^5 := by simpa using (step 1).trans ((step 2).trans ((step 3).trans (step 4)))
  have n2 : n^2≤n^5 := (step 2).trans ((step 3).trans (step 4))
  have n3 : n^3≤n^5 := (step 3).trans (step 4)
  have one : 1≤n^5 := np.trans_le n1
  have e1 : faceThreshold n (deepThreshold n)=6*n^5+2*n^3+5*n^2+2*n+1 := by
    unfold faceThreshold deepThreshold
    ring
  have e2 : 2*n*deepThreshold n+1=12*n^5+2*n+1 := by
    unfold deepThreshold
    ring
  have e3 : 2*n*sectorThreshold n (deepThreshold n)=12*n^5+2*n^2+4*n := by
    unfold sectorThreshold deepThreshold
    ring
  unfold additiveBound singleThreshold
  apply max_le
  · apply max_le
    · rw [e1]; omega
    · rw [e2]; omega
  · rw [e3]; omega

theorem long_of_above_additive {p : Fiber.G} (h : additiveBound n<dirLen p) :
    n<dirLen p := by
  have a : faceThreshold n (deepThreshold n)≤additiveBound n := le_trans (le_max_left _ _) (le_max_left _ _)
  have e : n<faceThreshold n (deepThreshold n) := by
    unfold faceThreshold
    have h := Nat.mul_le_mul_left n (show 1≤deepThreshold n+n+2*n*n+1 by omega)
    simp only [Nat.mul_one] at h
    omega
  omega

theorem face_threshold_gt_n (n M : Nat) : n<faceThreshold n M := by
  unfold faceThreshold
  have h := Nat.mul_le_mul_left n (show 1≤M+n+2*n*n+1 by omega)
  rw [Nat.mul_one] at h
  omega

/-- Full original nonempty cell compression across all channels, with
all three W1 cases. The exact original supports and both non-increasing
coordinates are preserved, and the subcritical finite bound is additive
O(n⁵) plus twice the actual directional budget. -/
theorem classA_support_compression (G : Graph n) (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (p : Fiber.G) (nonempty : ∃ U : InputSupport n,∃ y,inputSet G U p.1 p.2 y=true) :
    ∃ q : Fiber.G, q.1≤p.1 ∧ q.2≤p.2 ∧
      (dirLen q:ℝ)≤(additiveBound n:ℝ)+2*uniformBound n k ∧
      ∀ U y,inputSet G U q.1 q.2 y=inputSet G U p.1 p.2 y := by
  classical
  let M := deepThreshold n
  by_cases small : dirLen p≤additiveBound n
  · exact ⟨p,le_rfl,le_rfl,(Nat.cast_le.mpr small).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (uniform_nonneg n k))),fun _ _=>rfl⟩
  · have big : additiveBound n<dirLen p := by omega
    have nlong := long_of_above_additive big
    have base : singleThreshold n M≤additiveBound n := le_max_left _ _
    have lp : faceThreshold n M≤dirLen p := (le_trans (le_max_left _ _) base).trans big.le
    by_cases someNarrow : ∃ u, ActualDirection G u∧Near M u p
    · obtain ⟨u,act,near⟩ := someNarrow
      obtain ⟨q,qa,qb,ql,guard,shift,lq⟩ := one_narrow_trim act near (base.trans big.le)
      have b1 : (dirLen q:ℝ)≤(singleThreshold n M:ℝ)+(Period G u:ℝ) := by
        have h : (dirLen q:ℝ)≤((singleThreshold n M+Period G u:Nat):ℝ) := Nat.cast_le.mpr ql.le
        simpa only [Nat.cast_add] using h
      have b2 : (singleThreshold n M:ℝ)≤additiveBound n := Nat.cast_le.mpr base
      have b3 := actual_period_le_uniform G k pack subcritical u act
      have bn := uniform_nonneg n k
      have bound : (dirLen q:ℝ)≤(additiveBound n:ℝ)+2*uniformBound n k := by
        calc
          (dirLen q:ℝ) ≤ (singleThreshold n M:ℝ)+(Period G u:ℝ) := b1
          _ ≤ (additiveBound n:ℝ)+uniformBound n k := add_le_add b2 b3
          _ ≤ (additiveBound n:ℝ)+2*uniformBound n k := by linarith
      exact ⟨q,qa,qb,bound,fun U y=>(guarded_support_eq A k pack p q guard shift lp lq U y).symm⟩
    · have noNear : NoNarrow G M p := fun u hu hn=>someNarrow ⟨u,hu,hn⟩
      obtain ⟨U,y,hit⟩ := nonempty
      have br := actual_bracket_exists p U y hit nlong noNear
      obtain ⟨u,v,ua,va,up,vp,uv,adj⟩ := actual_adjacent_bracket p M (by omega) noNear br
      obtain ⟨q,qa,qb,ql,qSize,guard,noQ,shift⟩ := no_narrow_sector_trim ua va up vp uv adj nlong
      have b1 : (dirLen q:ℝ)≤(2*n*sectorThreshold n M:Nat)+(Period G u:ℝ)+(Period G v:ℝ) := by
        have e : (dirLen q:ℝ)≤((2*n*sectorThreshold n M+Period G u+Period G v:Nat):ℝ) := Nat.cast_le.mpr qSize
        simpa only [Nat.cast_add] using e
      have b2 : ((2*n*sectorThreshold n M:Nat):ℝ)≤additiveBound n := Nat.cast_le.mpr (le_max_right _ _)
      have b3 := actual_period_le_uniform G k pack subcritical u ua
      have b4 := actual_period_le_uniform G k pack subcritical v va
      have bound : (dirLen q:ℝ)≤(additiveBound n:ℝ)+2*uniformBound n k := by
        calc
          (dirLen q:ℝ)≤(2*n*sectorThreshold n M:Nat)+(Period G u:ℝ)+(Period G v:ℝ) := b1
          _≤(additiveBound n:ℝ)+uniformBound n k+uniformBound n k := add_le_add (add_le_add b2 b3) b4
          _=(additiveBound n:ℝ)+2*uniformBound n k := by ring
      have sp : SafeLength G M p := ⟨nlong,fun u ha hn=>False.elim (noNear u ha hn)⟩
      have sq : SafeLength G M q := ⟨ql,fun u ha hn=>False.elim (noQ u ha hn)⟩
      exact ⟨q,qa,qb,bound,fun U y=>(guarded_support_eq_general A k pack p q guard shift sp sq U y).symm⟩

/-- W1 paper equation (2), an explicit constant 18 at the original
state budget, for every input system on the actual A-class graph. -/
theorem classA_support_upper (G : Graph n) (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (p : Fiber.G) (nonempty : ∃ U : InputSupport n,∃ y,inputSet G U p.1 p.2 y=true) :
    ∃ q : Fiber.G, q.1≤p.1 ∧ q.2≤p.2 ∧
      (dirLen q:ℝ)≤18*(n:ℝ)^5+2*uniformBound n k ∧
      ∀ U y,inputSet G U q.1 q.2 y=inputSet G U p.1 p.2 y := by
  obtain ⟨q,qa,qb,ql,s⟩ := classA_support_compression G A k pack subcritical p nonempty
  have np : 0<n := by obtain ⟨U,y,h⟩ := nonempty; exact Fin.pos y
  have a : (additiveBound n:ℝ)≤18*(n:ℝ)^5 := by exact_mod_cast additive_bound_poly n np
  exact ⟨q,qa,qb,ql.trans (add_le_add_right a _),s⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.classA_support_upper
#print axioms ILR.G2Jan01.W1.classA_support_compression
#print axioms ILR.G2Jan01.W1.additive_bound_poly
