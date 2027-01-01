import G2Jan01K2FiberGeometry

/-! Finite ordering of the actual angular directions, without sorting by
floating point. The selected neighbor pair is among the *given complete*
direction list, and the same list is used when choosing an opponent
supporting normal. -/
namespace ILR.G2Jan01.Fiber

theorem height_antisymm (u v : V) : height u v= -height v u := by
  simp only [height,Int.mul_comm v.1 u.2,Int.mul_comm v.2 u.1]
  omega

theorem slope_order_trans {u v w : V}
    (ul : 0<len u) (vl : 0<len v) (wl : 0<len w)
    (uv : 0≤height u v) (vw : 0≤height v w) : 0≤height u w := by
  have e := det_height_identity u w v
  rw [height_antisymm w v,Int.neg_mul] at e
  have n1 := Int.mul_nonneg uv (by omega : 0≤len w)
  have n2 := Int.mul_nonneg vw (by omega : 0≤len u)
  by_cases no : height u w<0
  · have neg := Int.mul_lt_mul_of_pos_right no vl
    rw [Int.zero_mul] at neg
    omega
  · omega

theorem finite_slope_max (L : List V) (nonempty : L≠[])
    (positive : ∀ x∈L, 0<len x) :
    ∃ v, v∈L ∧ ∀ u∈L, 0≤height u v := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases nul : L=[]
    · subst L
      refine ⟨a,by simp,?_⟩
      intro v mem
      have e : v=a := by simpa using mem
      subst v
      simp [height_self]
    · obtain ⟨b,hb,top⟩ := ih nul (fun v h => positive v (List.mem_cons_of_mem _ h))
      have pa := positive a (by simp)
      have pb := positive b (List.mem_cons_of_mem _ hb)
      by_cases ab : 0≤height a b
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with eq | rem
        · subst u; exact ab
        · exact top u rem
      · refine ⟨a,by simp,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with eq | rem
        · subst u; simp [height_self]
        · exact slope_order_trans (positive u mem) pb pa (top u rem)
            (by have e := height_antisymm b a; omega)

theorem finite_slope_min (L : List V) (nonempty : L≠[])
    (positive : ∀ x∈L, 0<len x) :
    ∃ v, v∈L ∧ ∀ u∈L, 0≤height v u := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases nul : L=[]
    · subst L
      refine ⟨a,by simp,?_⟩
      intro v mem
      have e : v=a := by simpa using mem
      subst v
      simp [height_self]
    · obtain ⟨b,hb,bot⟩ := ih nul (fun v h => positive v (List.mem_cons_of_mem _ h))
      have pa := positive a (by simp)
      have pb := positive b (List.mem_cons_of_mem _ hb)
      by_cases ab : 0≤height a b
      · refine ⟨a,by simp,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with eq | rem
        · subst u; simp [height_self]
        · exact slope_order_trans pa pb (positive u mem) ab (bot u rem)
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with eq | rem
        · subst u; have e := height_antisymm b a; omega
        · exact bot u rem

/-- The finite complete real-direction list produces two neighbors around
an unaligned target. Every original direction belongs on one outside side,
so an opposing supporting ray cannot be hidden between them. -/
theorem finite_neighbor_pair (L : List V) (p : V)
    (positive : ∀ x∈L, 0<len x)
    (align : ∀ x∈L, height x p≠0)
    (left : ∃ x∈L, 0<height x p)
    (right : ∃ y∈L, 0<height p y) :
    ∃ a b, a∈L ∧ b∈L ∧ 0<height a p ∧ 0<height p b ∧
      ∀ v∈L, 0≤height v a ∨ 0≤height b v := by
  let lo := L.filter (fun x => decide (0<height x p))
  let hi := L.filter (fun x => decide (0<height p x))
  obtain ⟨a,ha,haP⟩ := left
  obtain ⟨b,hb,hPb⟩ := right
  have mlo : a∈lo := by simp [lo,ha,haP]
  have mhi : b∈hi := by simp [hi,hb,hPb]
  have nlo : lo≠[] := by intro e; simp [e] at mlo
  have nhi : hi≠[] := by intro e; simp [e] at mhi
  have plo : ∀ x∈lo, 0<len x := fun x hx => positive x (List.mem_filter.mp hx).1
  have phi : ∀ x∈hi, 0<len x := fun x hx => positive x (List.mem_filter.mp hx).1
  obtain ⟨a,ma,atop⟩ := finite_slope_max lo nlo plo
  obtain ⟨b,mb,bbot⟩ := finite_slope_min hi nhi phi
  have aL := List.mem_filter.mp ma
  have bL := List.mem_filter.mp mb
  have ap : 0<height a p := by simpa using aL.2
  have pb : 0<height p b := by simpa using bL.2
  refine ⟨a,b,aL.1,bL.1,ap,pb,?_⟩
  intro v hv
  by_cases h : 0<height v p
  · exact Or.inl (atop v (by simp [lo,hv,h]))
  · have eq := height_antisymm p v
    have h' : 0<height p v := by have := align v hv; omega
    exact Or.inr (bbot v (by simp [hi,hv,h']))

/-- An actual direction outside the neighbor sector that is strictly
violated at one endpoint cannot have the wrong sign at the other. -/
theorem neighbor_guard_sign {a b v : V}
    (ap : 0<len a) (bp : 0<len b) (vp : 0<len v)
    (ab : 0≤height a b) (adj : 0≤height v a ∨ 0≤height b v) (sgn : Int)
    (unit : sgn=1 ∨ sgn= -1) (badA : 0<sgn*height v a) :
    0≤sgn*height v b := by
  rcases unit with u | u
  · rw [u,Int.one_mul] at badA ⊢
    exact slope_order_trans vp ap bp (by omega) ab
  · rw [u,Int.neg_one_mul] at badA ⊢
    rcases adj with h | h
    · omega
    · have e := height_antisymm v b
      omega

/-- Exact determinant-normal inequality for a short representative inside
the chosen sector, with its scaled real coefficients. -/
theorem scaled_sector_guard (v a b p : V) (D A B H sgn : Int)
    (Dpos : 0<D) (Ahi : H*D≤A) (B0 : 0≤B) (H0 : 0≤H)
    (strict : 1≤sgn*height v a) (quiet : 0≤sgn*height v b)
    (scaled : scale D p=plus (scale A a) (scale B b)) :
    H≤sgn*height v p := by
  have eq := congrArg (fun t : V => height v t) scaled
  change height v (scale D p)=height v (plus (scale A a) (scale B b)) at eq
  rw [height_scale,height_add,height_scale,height_scale] at eq
  have sided := congrArg (fun z : Int => sgn*z) eq
  change sgn*(D*height v p)=sgn*(A*height v a+B*height v b) at sided
  rw [Int.mul_add,Int.mul_left_comm sgn D,Int.mul_left_comm sgn A,Int.mul_left_comm sgn B] at sided
  have A0 : 0≤A := by have z := Int.mul_nonneg H0 (show 0≤D by omega); omega
  have x := Int.mul_le_mul_of_nonneg_left strict A0
  rw [Int.mul_one] at x
  have y := Int.mul_nonneg B0 quiet
  have t : H*D≤(sgn*height v p)*D := by rw [Int.mul_comm (sgn*height v p) D]; omega
  exact Int.le_of_mul_le_mul_right t Dpos

end ILR.G2Jan01.Fiber

#print axioms ILR.G2Jan01.Fiber.finite_neighbor_pair
#print axioms ILR.G2Jan01.Fiber.neighbor_guard_sign
#print axioms ILR.G2Jan01.Fiber.scaled_sector_guard
