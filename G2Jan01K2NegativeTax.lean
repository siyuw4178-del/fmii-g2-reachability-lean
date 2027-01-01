import G2Jan01K2GroupConeCompress

namespace ILR.G2Jan01.Fiber

def normalScore (a : G) (sgn : Int) (v : G) : Int := sgn*detN a v
def negativeWeight (a : G) (sgn : Int) (v : G) : Nat := (-normalScore a sgn v).toNat
def negativeFilter (a : G) (sgn : Int) (v : G) : Bool := decide (normalScore a sgn v<0)

theorem positive_weight_count {α : Type} (f : α→Nat) (xs : List α)
    (h : ∀ v∈xs, 0<f v) : xs.length≤weights f xs := by
  induction xs with
  | nil => simp [weights]
  | cons a xs ih =>
    have p := h a (by simp)
    have q := ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))
    simp [weights,List.sum_cons] at q ⊢
    omega

theorem negative_weight_pos (a : G) (sgn : Int) (v : G)
    (h : negativeFilter a sgn v=true) : 0<negativeWeight a sgn v := by
  have e : normalScore a sgn v<0 := of_decide_eq_true h
  simp only [negativeWeight]
  omega

theorem negative_mass_score (a : G) (sgn : Int) (xs : List G)
    (bad : ∀ v∈xs, negativeFilter a sgn v=true) :
    sgn*height (inc a) (mass xs)= -(weights (negativeWeight a sgn) xs:Int) := by
  induction xs with
  | nil => simp [mass,inc,parikhSum,height,weights]
  | cons v xs ih =>
    have p : normalScore a sgn v<0 := of_decide_eq_true (bad v (by simp))
    have q := ih (fun x h=>bad x (List.mem_cons_of_mem _ h))
    have negcast : (negativeWeight a sgn v:Int)= -normalScore a sgn v := by
      simp only [negativeWeight]
      rw [Int.toNat_of_nonneg (by omega)]
    change sgn*height (inc a) (mass ([v]++xs))=_
    rw [mass_append,mass_single,height_add,Int.mul_add]
    simp only [weights,List.map_cons,List.sum_cons,Int.ofNat_add] at q ⊢
    change sgn*detN a v+sgn*height (inc a) (mass xs)=_
    change (negativeWeight a sgn v:Int)= -(sgn*detN a v) at negcast
    omega

/-- High negative tax case: select bounded true P-generators so the full
new target, including its actual reference bias, violates the genuine
supporting normal beyond n|a|. -/
theorem negative_tax_cut (a base : G) (sgn : Int) (xs : List G) (n : Nat)
    (unit : sgn=1 ∨ sgn= -1) (an : a.1+a.2≤n)
    (bn : base.1+base.2≤6*n) (bounds : GenBudget n xs)
    (big : 8*(n*n)<weights (negativeWeight a sgn) (xs.filter (negativeFilter a sgn))) :
    ∃ keep del : List G, (∀ v∈keep, v∈xs) ∧ (∀ v∈del, v∈xs) ∧
      mass xs=plus (mass keep) (mass del) ∧ fee keep≤(8*(n*n)+1)*n ∧
      n<base.1+base.2+fee keep ∧
      (n:Int)*len (inc a)< -(sgn*detN a (base.1+(parikhSum keep).1,base.2+(parikhSum keep).2)) := by
  obtain ⟨keep,del,short,neg,bad,dm,eq⟩ := negative_cut (negativeWeight a sgn) xs (8*(n*n))
    (negativeFilter a sgn) (fun v _ h=>negative_weight_pos a sgn v h) big
  have km : ∀ v∈keep, v∈xs := fun v h=>(bad v h).1
  have score := negative_mass_score a sgn keep (fun v h=>(bad v h).2)
  let tgt : G := (base.1+(parikhSum keep).1,base.2+(parikhSum keep).2)
  have te : inc tgt=plus (inc base) (mass keep) := by
    apply Prod.ext <;> simp [tgt,plus,inc,mass,Int.ofNat_add]
  have th : sgn*detN a tgt=sgn*detN a base-(weights (negativeWeight a sgn) keep:Int) := by
    change sgn*height (inc a) (inc tgt)=sgn*height (inc a) (inc base)-_
    rw [te,height_add,Int.mul_add,score]
    omega
  have al : len (inc a)≤(n:Int) := by simp [len,inc]; omega
  have bl : len (inc base)≤6*(n:Int) := by simp [len,inc]; omega
  have ap : 0≤len (inc a) := by simp [len,inc]; omega
  have bp : 0≤len (inc base) := by simp [len,inc]; omega
  have be := Int.mul_le_mul al bl bp (by omega : 0≤(n:Int))
  have e : (n:Int)*(6*(n:Int))=6*((n:Int)*n) := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  rw [e] at be
  obtain ⟨lo,hi⟩ := natHeight_bound a base
  have bs : sgn*detN a base≤len (inc a)*len (inc base) := by
    rcases unit with one|one
    · rw [one,Int.one_mul]
      exact hi
    · rw [one,Int.neg_one_mul]
      change -(len (inc a)*len (inc base))≤detN a base at lo
      omega
  have lim := Int.mul_le_mul_of_nonneg_left al (show 0≤(n:Int) by omega)
  have neg' : (8:Int)*((n:Int)*n)<(weights (negativeWeight a sgn) keep:Int) := by exact_mod_cast neg
  have far : (n:Int)*len (inc a)< -(sgn*detN a tgt) := by omega
  have long : n<base.1+base.2+fee keep := by
    by_cases no : n<base.1+base.2+fee keep
    · exact no
    · have l : len (inc tgt)≤(n:Int) := by simp [tgt,len,inc]; simp only [fee] at no; omega
      have z := Int.mul_le_mul_of_nonneg_left l ap
      obtain ⟨h1,h2⟩ := natHeight_bound a tgt
      have bad : -(sgn*detN a tgt)≤len (inc a)*len (inc tgt) := by
        rcases unit with one|one
        · rw [one,Int.one_mul]
          change -(len (inc a)*len (inc tgt))≤detN a tgt at h1
          omega
        · rw [one,Int.neg_one_mul,Int.neg_neg]
          exact h2
      rw [Int.mul_comm (len (inc a)) (n:Int)] at z
      omega
  exact ⟨keep,del,km,dm,eq,Nat.le_trans (fee_le_length n keep (fun v h=>bounds v (km v h))) (Nat.mul_le_mul_right n short),
    long,far⟩

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.negative_tax_cut
