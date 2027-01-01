import G2Jan01K2OneActiveCut

namespace ILR.G2Jan01.Fiber

theorem pivot_weights (a : G) (xs : List G) : weights (pivot a) xs=pivot a (parikhSum xs) := by
  induction xs with
  | nil => simp [weights,pivot,parikhSum]
  | cons x xs ih =>
    by_cases h : 0<a.1
    · simp [weights,pivot,h,parikhSum,List.sum_cons] at ih ⊢; exact ih
    · simp [weights,pivot,h,parikhSum,List.sum_cons] at ih ⊢; exact ih

theorem height_right_nonnegative_mass (b : G) (xs : List G)
    (h : ∀ v∈xs, 0≤height (inc v) (inc b)) :
    0≤height (mass xs) (inc b) := by
  induction xs with
  | nil => simp [mass,inc,parikhSum,height]
  | cons v xs ih =>
    have q := h v (by simp)
    have r := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    change 0≤height (mass ([v]++xs)) (inc b)
    rw [mass_append,mass_single,height_left_add]
    omega

theorem rank1_parallel_mass (a : G) (xs : List G) (h : ∀ v∈xs, detN a v=0) :
    detN a (parikhSum xs)=0 := by
  induction xs with
  | nil => simp [detN,height,inc,parikhSum]
  | cons x xs ih =>
    have q := h x (by simp)
    have r := ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))
    simp only [detN,height,inc,parikhSum,Int.ofNat_add,Int.mul_add] at q r ⊢
    omega

/-- Uniform original cone compression in rank two or rank one. Every
deleted vector is an original occurrence in xs, and its entire sum is
a genuine nonnegative list of the selected other-group rays. -/
theorem actual_cone_compress (a b : G) (n : Nat) (xs : List G)
    (ap : 0<a.1+a.2) (bp : 0<b.1+b.2)
    (an : a.1+a.2≤n) (bn : b.1+b.2≤n)
    (pos : 0≤detN a b)
    (inside : ∀ v∈xs, 0≤detN a v ∧ 0≤detN v b) :
    ∃ keep del pay : List G, keep.length≤n*n ∧
      (∀ v∈keep, v∈xs) ∧ (∀ v∈del, v∈xs) ∧ (∀ v∈pay, v=a ∨ v=b) ∧
      mass xs=plus (mass keep) (mass del) ∧ mass pay=mass del := by
  by_cases strict : 0<detN a b
  · obtain ⟨ret,del,small,rm,dm,eq,lat⟩ := compress_residue a b strict xs
    have size := det_fee_le_sq a b n strict an bn
    have hA : 0≤height (inc a) (mass del) :=
      height_nonnegative_mass a del (fun v h=>(inside v (dm v h)).1)
    have hB : 0≤height (mass del) (inc b) :=
      height_right_nonnegative_mass b del (fun v h=>(inside v (dm v h)).2)
    obtain ⟨k,l,r,b'⟩ := lat
    have h := cone_lattice_coefficients_nonnegative (inc a) (inc b) (mass del) k l strict hA hB r b'
    let pay := List.replicate k.toNat a++List.replicate l.toNat b
    refine ⟨ret,del,pay,by omega,rm,dm,?_,eq,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with x|x
      · exact Or.inl (List.eq_of_mem_replicate x)
      · exact Or.inr (List.eq_of_mem_replicate x)
    · rw [show pay=List.replicate k.toNat a++List.replicate l.toNat b from rfl,mass_append,mass_repeat,mass_repeat,
        Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2]
      exact (Prod.ext r b').symm
  · have par : detN a b=0 := by omega
    have ap' : 0<len (inc a) := by simp [len,inc]; omega
    have bp' : 0<len (inc b) := by simp [len,inc]; omega
    have col : ∀ v∈xs, detN a v=0 := by
      intro v hv
      obtain ⟨l,r⟩ := inside v hv
      have anti := height_antisymm (inc b) (inc v)
      change detN b v= -detN v b at anti
      have e := det_height_identity (inc a) (inc b) (inc v)
      change detN a v*len (inc b)-detN b v*len (inc a)=detN a b*len (inc v) at e
      rw [par,Int.zero_mul,anti,Int.neg_mul] at e
      have x := Int.mul_nonneg r (show 0≤len (inc a) by omega)
      have le : detN a v*len (inc b)≤0*len (inc b) := by rw [Int.zero_mul]; omega
      exact Int.le_antisymm (Int.le_of_mul_le_mul_right le bp') l
    let M := pivot a a
    have Mp : 0<M := pivot_pos a ap
    obtain ⟨ret,del,short,perm,_,div⟩ := parallel_instance_compress M Mp (pivot a) xs
    have rm : ∀ v∈ret, v∈xs := fun v h=>perm.mem_iff.mp (List.mem_append.mpr (Or.inl h))
    have dm : ∀ v∈del, v∈xs := fun v h=>perm.mem_iff.mp (List.mem_append.mpr (Or.inr h))
    have e := pivot_weights a del
    rw [e] at div
    obtain ⟨k,eq⟩ := div
    have k0 : 0≤k := by
      by_cases h : 0≤k
      · exact h
      · have t := Int.mul_pos (show 0<(M:Int) by omega) (show 0< -k by omega)
        rw [Int.mul_neg] at t
        omega
    have pe : pivot a (parikhSum del)=k.toNat*pivot a a := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.mul_comm]
      exact eq
    have lat := rank1_parallel_mass a del (fun v h=>col v (dm v h))
    obtain ⟨ar,ab⟩ := parallel_pivot_vector a (parikhSum del) k.toNat ap lat pe
    have sz : M≤n := Nat.le_trans (pivot_le a) an
    have np : 0<n := by omega
    have ns : n≤n*n := by have t:=Nat.mul_le_mul_left n np; simpa using t
    refine ⟨ret,del,List.replicate k.toNat a,by omega,rm,dm,?_,?_,?_⟩
    · intro v hv
      exact Or.inl (List.eq_of_mem_replicate hv)
    · have h := mass_perm perm
      rw [mass_append] at h
      exact h.symm
    · rw [mass_repeat,Int.toNat_of_nonneg k0]
      apply Prod.ext
      · simp only [mass,inc,scale]
        have e := congrArg (fun x : Nat=>(x:Int)) ar
        change ((parikhSum del).1:Int)=((k.toNat*a.1:Nat):Int) at e
        rw [Int.ofNat_mul,Int.toNat_of_nonneg k0] at e
        exact e.symm
      · simp only [mass,inc,scale]
        have e := congrArg (fun x : Nat=>(x:Int)) ab
        change ((parikhSum del).2:Int)=((k.toNat*a.2:Nat):Int) at e
        rw [Int.ofNat_mul,Int.toNat_of_nonneg k0] at e
        exact e.symm

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.actual_cone_compress
