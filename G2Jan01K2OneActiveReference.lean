import G2Jan01K2GroupedAssembly

namespace ILR.G2Jan01

open Fiber

/-- W1c full original one-active-family theorem. Reference trace already
meets every genuine P-cycle, and original-reference difference is a true
P-list. The other group's complete real circle cone is derived, not
assumed. Both high-tax and low-tax branches, rank1/2 or empty complement,
are mechanically joined to the full original competitor graph. -/
theorem cubic_one_active_reference (G : Graph n) (U : InputSupport n)
    (P : CircleGroup G) (meet : GroupIntersects G P) (otherMeet : GroupIntersects G (fun u p=>¬P u p))
    (u w : Fin n) (ref : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c → P v c → ∃ z,z∈vertices c ∧ z∈u::vertices ref)
    (old : Fiber.G) (iso : IsPoint (inputSet G U old.1 old.2) w)
    (xs : List Fiber.G) (mem : ∀ v∈xs, v∈selectedVectors G P)
    (rel : inc old=plus (inc (totalRed color ref,totalBlue color ref)) (mass xs)) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let base : Fiber.G := (totalRed color ref,totalBlue color ref)
  let B := 8*(n*n)
  have baseN : base.1+base.2≤6*n := by
    have cnt := total_counts_length color ref
    simp only [base]; omega
  have np : 0<n := by have ll := u.isLt; omega
  have n2p : 1≤n*n := Nat.mul_pos np np
  have nn : n≤n*n := by have z:=Nat.mul_le_mul_left n np; simpa using z
  have n3 : n*n≤n*n*n := by have z:=Nat.mul_le_mul_left (n*n) np; simpa using z
  have capN : cubicCap n=200*(n*n*n) := rfl
  by_cases short : old.1+old.2≤cubicCap n
  · exact ⟨_,_,short,iso⟩
  have longOld : cubicCap n<old.1+old.2 := by omega
  have oldFee : old.1+old.2=base.1+base.2+fee xs := by
    have a := congrArg Prod.fst rel
    have b := congrArg Prod.snd rel
    simp only [inc,plus,mass] at a b
    simp only [base,fee]
    omega
  have long : n<base.1+base.2+fee xs := by omega
  have budget : GenBudget n xs := fun v hv=>selectedVectors_budget G P v (mem v hv)
  have positive : ∀ v∈xs, 0<v.1+v.2 := by
    intro v hv
    obtain ⟨uo,p,cy,_,rfl⟩ := (selectedVectors_iff G P v).mp (mem v hv)
    have h := cy.1
    simp [circleVector,counts_length]
    omega
  have finish : ∀ keep del : List Fiber.G, (∀ v∈keep, v∈xs) → (∀ v∈del, v∈xs) →
      mass xs=plus (mass keep) (mass del) →
      n<base.1+base.2+fee keep →
      base.1+base.2+fee keep≤cubicCap n →
      VectorGroupGuard G P (base.1+(parikhSum keep).1,base.2+(parikhSum keep).2) del →
      ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
    intro k d km dm eq high low guard
    have oldEq : inc old=plus (inc base) (plus (mass k) (mass d)) := by rw [←eq]; exact rel
    have isop := grouped_realize_split G U P meet otherMeet u w ref color hit tr anchored old iso k d
      (fun v h=>mem v (km v h)) (fun v h=>mem v (dm v h)) oldEq high guard
    exact ⟨base.1+(parikhSum k).1,base.2+(parikhSum k).2,by simp only [fee] at low; omega,isop⟩
  let pref := xs.take (n+1)
  let tail := xs.drop (n+1)
  have eqX : pref++tail=xs := List.take_append_drop _ _
  let L := (selectedVectors G (fun v c=>¬P v c)).map inc
  by_cases empty : L=[]
  · have noOther : ∀ v c, SimpleCycle G v c→P v c := by
      intro v c h
      by_cases no : P v c
      · exact no
      · have m : circleVector c∈selectedVectors G (fun v c=>¬P v c) :=
          (selectedVectors_iff G _ _).mpr ⟨v,c,h,no,rfl⟩
        have ll : inc (circleVector c)∈L := List.mem_map.mpr ⟨_,m,rfl⟩
        rw [empty] at ll
        simp at ll
    obtain ⟨prefLen,prefHigh⟩ := protect_prefix xs n (base.1+base.2) positive long
    have pf := fee_le_length n pref (fun v hv=>budget v (List.mem_of_mem_take hv))
    have pp : pref.length≤n+1 := prefLen
    have pp' : pref.length≤2*(n*n) := by omega
    have fcap := Nat.mul_le_mul_right n pp'
    rw [Nat.mul_assoc 2 (n*n) n] at fcap
    exact finish pref tail (fun v h=>List.mem_of_mem_take h) (fun v h=>List.mem_of_mem_drop h)
      (by rw [←eqX,mass_append]) prefHigh (by omega) (Or.inr (Or.inr noOther))
  · have lPos : ∀ v∈L, 0<len v := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      obtain ⟨u,p,cy,_,rfl⟩ := (selectedVectors_iff G _ _).mp ha
      exact cycleVector_pos cy
    obtain ⟨a0,aL,bot⟩ := finite_slope_min L empty lPos
    obtain ⟨b0,bL,top⟩ := finite_slope_max L empty lPos
    obtain ⟨a,aD,ae⟩ := List.mem_map.mp aL
    obtain ⟨b,bD,be⟩ := List.mem_map.mp bL
    subst a0
    subst b0
    obtain ⟨ua,qa,ca,da,ea⟩ := (selectedVectors_iff G _ _).mp aD
    obtain ⟨ub,qb,cb,db,eb⟩ := (selectedVectors_iff G _ _).mp bD
    subst a
    subst b
    let a := circleVector qa
    let b := circleVector qb
    have ap : 0<a.1+a.2 := by have hh := ca.1; simp [a,circleVector,counts_length]; omega
    have bp : 0<b.1+b.2 := by have hh := cb.1; simp [b,circleVector,counts_length]; omega
    have an : a.1+a.2≤n := cycleVector_le ca
    have bn : b.1+b.2≤n := cycleVector_le cb
    have pos : 0≤detN a b := bot _ bL
    have leftNorm : ∀ v c, SimpleCycle G v c → ¬P v c → 0≤normalScore a 1 (circleVector c) := by
      intro v c cy dis
      have h : inc (circleVector c)∈L := List.mem_map.mpr ⟨_,(selectedVectors_iff G _ _).mpr ⟨v,c,cy,dis,rfl⟩,rfl⟩
      simpa [normalScore] using bot _ h
    have rightNorm : ∀ v c, SimpleCycle G v c → ¬P v c → 0≤normalScore b (-1) (circleVector c) := by
      intro v c cy dis
      have h : inc (circleVector c)∈L := List.mem_map.mpr ⟨_,(selectedVectors_iff G _ _).mpr ⟨v,c,cy,dis,rfl⟩,rfl⟩
      have q := top _ h
      change 0≤height (inc (circleVector c)) (inc b) at q
      have anti := height_antisymm (inc b) (inc (circleVector c))
      change detN b (circleVector c)= -height (inc (circleVector c)) (inc b) at anti
      simp only [normalScore,Int.neg_one_mul]
      omega
    have tailB : GenBudget n tail := fun v hv=>budget v (List.mem_of_mem_drop hv)
    have highFinish : ∀ a : Fiber.G, ∀ sgn : Int,
      (sgn=1 ∨ sgn= -1) → a.1+a.2≤n →
      (∀ u p, SimpleCycle G u p → ¬P u p → 0≤normalScore a sgn (circleVector p)) →
      B<weights (negativeWeight a sgn) (tail.filter (negativeFilter a sgn)) →
      ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
      intro a sgn unit an norm high
      obtain ⟨k,d,km,dm,eq,feeB,newLong,far⟩ := negative_tax_cut a base sgn tail n unit an baseN tailB high
      have md : ∀ v∈pref++d, v∈xs := by
        intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop (dm v h)
      have eqM : mass xs=plus (mass k) (mass (pref++d)) := by
        rw [←eqX,mass_append,eq,mass_append]
        apply Prod.ext <;> simp only [plus] <;> omega
      have bnd : (8*(n*n)+1)*n≤9*(n*n*n) := by
        have a : 8*(n*n)+1≤9*(n*n) := by omega
        have b := Nat.mul_le_mul_right n a
        rw [Nat.mul_assoc 9 (n*n) n] at b
        exact b
      exact finish k (pref++d) (fun v h=>List.mem_of_mem_drop (km v h)) md eqM newLong
        (by omega) (Or.inr (Or.inl ⟨a,sgn,unit,norm,far⟩))
    by_cases highA : B<weights (negativeWeight a 1) (tail.filter (negativeFilter a 1))
    · exact highFinish a 1 (Or.inl rfl) an leftNorm highA
    · by_cases highB : B<weights (negativeWeight b (-1)) (tail.filter (negativeFilter b (-1)))
      · exact highFinish b (-1) (Or.inr rfl) bn rightNorm highB
      · change ¬8*(n*n)<weights (negativeWeight a 1) ((xs.drop (n+1)).filter (negativeFilter a 1)) at highA
        change ¬8*(n*n)<weights (negativeWeight b (-1)) ((xs.drop (n+1)).filter (negativeFilter b (-1))) at highB
        obtain ⟨k,d,pay,km,dm,pm,eq,eqPay,f,newLong⟩ :=
          low_tax_cone_cut a b base xs n ap bp an bn pos budget positive long (by omega) (by omega)
        have bound : (n+1+17*(n*n))*n≤19*(n*n*n) := by
          have z : n+1+17*(n*n)≤19*(n*n) := by omega
          have zz := Nat.mul_le_mul_right n z
          rw [Nat.mul_assoc 19 (n*n) n] at zz
          exact zz
        have mm : ∀ v∈pay, v∈selectedVectors G (fun u p=>¬P u p) := by
          intro v hv
          rcases pm v hv with e|e
          · rw [e]; exact aD
          · rw [e]; exact bD
        exact finish k d km dm eq newLong (by omega) (Or.inl ⟨pay,mm,eqPay⟩)

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_one_active_reference
