import G2Jan01K2NegativeTax

namespace ILR.G2Jan01.Fiber

theorem weights_filter_le (f : α→Nat) (xs : List α) (g : α→Bool) :
    weights f (xs.filter g)≤weights f xs := by
  induction xs with
  | nil => simp [weights]
  | cons x xs ih =>
    cases h : g x <;> simp [List.filter_cons,h,weights,List.sum_cons] at ih ⊢ <;> omega

theorem filter_twice_commute (g h : α→Bool) (xs : List α) :
    (xs.filter g).filter h=(xs.filter h).filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : g x <;> cases b : h x <;> simp [List.filter_cons,a,b,ih]

/-- Low normal taxes: protect a true positive prefix, retain both exterior
families at total O(n²) cardinality, and compress the entire cone interior
into a real other-family pump. The target fee and exact deleted vector
are bounded without restoration of any discarded abstract point. -/
theorem low_tax_cone_cut (a b base : G) (xs : List G) (n : Nat)
    (ap : 0<a.1+a.2) (bp : 0<b.1+b.2)
    (an : a.1+a.2≤n) (bn : b.1+b.2≤n) (pos : 0≤detN a b)
    (bounds : GenBudget n xs) (positive : ∀ v∈xs, 0<v.1+v.2)
    (long : n<base.1+base.2+fee xs)
    (lowA : weights (negativeWeight a 1)
                ((xs.drop (n+1)).filter (negativeFilter a 1))≤8*(n*n))
    (lowB : weights (negativeWeight b (-1))
                ((xs.drop (n+1)).filter (negativeFilter b (-1)))≤8*(n*n)) :
    ∃ keep del pay : List G, (∀ v∈keep, v∈xs) ∧ (∀ v∈del, v∈xs) ∧
      (∀ v∈pay, v=a ∨ v=b) ∧ mass xs=plus (mass keep) (mass del) ∧ mass pay=mass del ∧
      fee keep≤(n+1+17*(n*n))*n ∧ n<base.1+base.2+fee keep := by
  let B := 8*(n*n)
  let pref := xs.take (n+1)
  let tail := xs.drop (n+1)
  let badA := negativeFilter a 1
  let badB := negativeFilter b (-1)
  let A := tail.filter badA
  let rest := tail.filter (fun x=> !badA x)
  let F := rest.filter badB
  let C := rest.filter (fun x=> !badB x)
  have pe := List.take_append_drop (n+1) xs
  have Ac : A.length≤B := by
    have le := positive_weight_count (negativeWeight a 1) A
      (fun v h=>negative_weight_pos a 1 v (List.mem_filter.mp h).2)
    change weights (negativeWeight a 1) A≤B at lowA
    omega
  have Fc : F.length≤B := by
    have le := positive_weight_count (negativeWeight b (-1)) F
      (fun v h=>negative_weight_pos b (-1) v (List.mem_filter.mp h).2)
    have eq : F=(tail.filter badB).filter (fun x=> !badA x) := filter_twice_commute _ _ _
    have h := weights_filter_le (negativeWeight b (-1)) (tail.filter badB) (fun x=> !badA x)
    rw [←eq] at h
    change weights (negativeWeight b (-1)) (tail.filter badB)≤B at lowB
    omega
  have Cm : ∀ v∈C, v∈tail := by
    intro v hv
    exact (List.mem_filter.mp (List.mem_filter.mp hv).1).1
  have inside : ∀ v∈C, 0≤detN a v ∧ 0≤detN v b := by
    intro v h
    have notB : (!badB v)=true := (List.mem_filter.mp h).2
    have notA : (!badA v)=true := (List.mem_filter.mp (List.mem_filter.mp h).1).2
    have pA : ¬normalScore a 1 v<0 := by simpa [badA,negativeFilter] using notA
    have pB : ¬normalScore b (-1) v<0 := by simpa [badB,negativeFilter] using notB
    simp only [normalScore,Int.one_mul,Int.neg_one_mul] at pA pB
    have anti := height_antisymm (inc b) (inc v)
    change detN b v= -detN v b at anti
    omega
  obtain ⟨r,d,pay,small,rm,dm,paym,eqD,eqP⟩ := actual_cone_compress a b n C ap bp an bn pos inside
  let keep := pref++A++F++r
  have keepmem : ∀ v∈keep, v∈xs := by
    intro v hv
    simp only [keep,List.mem_append] at hv
    rcases hv with ((h|h)|h)|h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_filter.mp h).1
    · exact List.mem_of_mem_drop (List.mem_filter.mp (List.mem_filter.mp h).1).1
    · exact List.mem_of_mem_drop (Cm v (rm v h))
  have delmem : ∀ v∈d, v∈xs := fun v h=> List.mem_of_mem_drop (Cm v (dm v h))
  have p1 := mass_perm (List.filter_append_perm badA tail)
  have p2 := mass_perm (List.filter_append_perm badB rest)
  change mass (A++rest)=mass tail at p1
  change mass (F++C)=mass rest at p2
  rw [mass_append] at p1 p2
  have h1 : mass xs=plus (mass pref) (mass tail) := by
    conv => lhs; rw [←pe,mass_append]
  have full : mass xs=plus (mass keep) (mass d) := by
    rw [h1,show mass tail=plus (mass A) (mass rest) from p1.symm,
      show mass rest=plus (mass F) (mass C) from p2.symm,eqD]
    simp only [keep,mass_append]
    apply Prod.ext <;> simp only [plus] <;> omega
  obtain ⟨prelen,prelong⟩ := protect_prefix xs n (base.1+base.2) positive long
  have count : keep.length≤n+1+17*(n*n) := by
    simp only [keep,List.length_append]
    change pref.length≤n+1 at prelen
    change A.length≤8*(n*n) at Ac
    change F.length≤8*(n*n) at Fc
    omega
  have keepFee := Nat.le_trans (fee_le_length n keep (fun v hv=>bounds v (keepmem v hv))) (Nat.mul_le_mul_right n count)
  have longKeep : n<base.1+base.2+fee keep := by
    simp only [keep,fee_append]
    change n<base.1+base.2+fee pref at prelong
    omega
  exact ⟨keep,d,pay,keepmem,delmem,paym,full,eqP,keepFee,longKeep⟩

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.low_tax_cone_cut
