import G2Jan01K2ColorSwap

namespace ILR.G2Jan01.Fiber

/-- An exact finite complete direction arrangement: if p is not outside
its full extremal rays, there is an adjacent pair straddling it, allowing
alignment with a real direction. -/
theorem finite_sector_or_extreme (L : List V) (p : V)
    (positive : ∀ x∈L, 0<len x) (pp : 0<len p)
    (rankTwo : ∃ a∈L, ∃ b∈L, height a b≠0) :
    (∃ a∈L, ∃ d∈L, 0<height a d ∧ height a p≤0 ∧
         (∀ v∈L, 0≤height a v) ∧ (∀ v∈L, height a v≠0 → 0≤height d v))
    ∨ (∃ a∈L, ∃ d∈L, 0<height d a ∧ height p a≤0 ∧
         (∀ v∈L, 0≤height v a) ∧ (∀ v∈L, height v a≠0 → 0≤height v d))
    ∨ (∃ a∈L, ∃ b∈L, 0<height a b ∧ 0≤height a p ∧ 0<height p b ∧
         ∀ v∈L, 0≤height v a ∨ 0≤height b v) := by
  obtain ⟨x,xL,y,yL,xy⟩ := rankTwo
  have nonempty : L≠[] := by intro e; rw [e] at xL; simp at xL
  obtain ⟨mn,mnL,bot⟩ := finite_slope_min L nonempty positive
  obtain ⟨mx,mxL,top⟩ := finite_slope_max L nonempty positive
  have strict : 0<height mn mx := by
    have low := bot mx mxL
    by_cases ne : 0<height mn mx
    · exact ne
    · have eq : height mn mx=0 := by omega
      have every : ∀ v∈L, height mn v=0 := by
        intro v hv
        have id := det_height_identity mn mx v
        rw [eq,Int.zero_mul] at id
        have l := bot v hv
        have t := top v hv
        have ar := height_antisymm mx v
        rw [ar,Int.neg_mul] at id
        have z := Int.mul_nonneg t (show 0≤len mn by have := positive mn mnL; omega)
        have p := positive mx mxL
        have le : height mn v*len mx≤0*len mx := by rw [Int.zero_mul]; omega
        exact Int.le_antisymm (Int.le_of_mul_le_mul_right le p) l
      have ex := every x xL
      have ey := every y yL
      have eq2 := det_height_identity x y mn
      rw [height_antisymm x mn,height_antisymm y mn,ex,ey] at eq2
      have z : height x y*len mn=0 := by simpa using eq2.symm
      rcases Int.mul_eq_zero.mp z with h|h
      · contradiction
      · have h' := positive mn mnL
        omega
  by_cases lm : height mn p≤0
  · left
    let R := L.filter (fun v=>decide (0<height mn v))
    have mv : mx∈R := by simp [R,mxL,strict]
    have rn : R≠[] := by intro e; rw [e] at mv; simp at mv
    obtain ⟨d,dd,least⟩ := finite_slope_min R rn (fun v h=>positive v (List.mem_filter.mp h).1)
    have dh := List.mem_filter.mp dd
    refine ⟨mn,mnL,d,dh.1,of_decide_eq_true dh.2,lm,bot,?_⟩
    intro v hv neq
    have h : 0<height mn v := by have z := bot v hv; omega
    exact least v (by simp [R,hv,h])
  · by_cases rm : height p mx≤0
    · right; left
      let R := L.filter (fun v=>decide (0<height v mx))
      have mv : mn∈R := by simp [R,mnL,strict]
      have rn : R≠[] := by intro e; rw [e] at mv; simp at mv
      obtain ⟨d,dd,great⟩ := finite_slope_max R rn (fun v h=>positive v (List.mem_filter.mp h).1)
      have dh := List.mem_filter.mp dd
      refine ⟨mx,mxL,d,dh.1,of_decide_eq_true dh.2,rm,top,?_⟩
      intro v hv neq
      have h : 0<height v mx := by have z := top v hv; omega
      exact great v (by simp [R,hv,h])
    · right; right
      let lo := L.filter (fun v=>decide (0≤height v p))
      let hi := L.filter (fun v=>decide (0<height p v))
      have mlo : mn∈lo := by simp [lo,mnL,show 0≤height mn p by omega]
      have mhi : mx∈hi := by simp [hi,mxL,show 0<height p mx by omega]
      have ln : lo≠[] := by intro e; rw [e] at mlo; simp at mlo
      have hn : hi≠[] := by intro e; rw [e] at mhi; simp at mhi
      obtain ⟨a,ma,atop⟩ := finite_slope_max lo ln (fun v h=>positive v (List.mem_filter.mp h).1)
      obtain ⟨b,mb,bbot⟩ := finite_slope_min hi hn (fun v h=>positive v (List.mem_filter.mp h).1)
      have ah := List.mem_filter.mp ma
      have bh := List.mem_filter.mp mb
      have ap : 0≤height a p := of_decide_eq_true ah.2
      have pb : 0<height p b := of_decide_eq_true bh.2
      have ab : 0<height a b := by
        have e := det_height_identity a b p
        rw [height_antisymm b p,Int.neg_mul] at e
        have one := Int.mul_nonneg ap (show 0≤len b by have := positive b bh.1; omega)
        have two := Int.mul_pos pb (positive a ah.1)
        have f : 0*len p<height a b*len p := by rw [Int.zero_mul]; omega
        exact Int.lt_of_mul_lt_mul_right f (by omega)
      refine ⟨a,ah.1,b,bh.1,ab,ap,pb,?_⟩
      intro v hv
      by_cases h : 0≤height v p
      · exact Or.inl (atop v (by simp [lo,hv,h]))
      · have e := height_antisymm v p
        exact Or.inr (bbot v (by simp [hi,hv,show 0<height p v by omega]))

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.finite_sector_or_extreme
