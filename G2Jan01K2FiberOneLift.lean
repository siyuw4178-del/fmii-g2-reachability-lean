import G2Jan01K2FiberTwoTrim

namespace ILR.G2Jan01.Fiber

theorem len_scale (k : Int) (v : V) : len (scale k v)=k*len v := by
  simp only [len,scale,Int.mul_add]
theorem len_plus (x y : V) : len (plus x y)=len x+len y := by
  simp only [len,plus]
  omega

/-- W2b §3.2: exact nonnegative actual a-turn lift of a true short
representative, preserving the other coordinate, congruence and the
positivity of the deleted quantity for a genuinely longer input. -/
theorem one_direction_lift (Ds : List G) (a b : G) (n H e B R : Nat)
    (all : GenBudget n Ds) (ha : a∈Ds) (hb : b∈Ds)
    (pos : 0<detN a b) (ep : 0<e)
    (r : List G) (rDs : ∀ v∈r, v∈Ds) (rFee : fee r≤R)
    {m : V} (along : Along (inc a) (minus m (mass r)))
    (beta : height (inc a) m≤(B:Int)*detN a b)
    (large : (max ((H+e+B)*n) (R+e*n):Nat)<len m) :
    ∃ ys : List G, ∃ l : Nat, (∀ v∈ys, v∈Ds) ∧
      fee ys≤max ((H+e+B)*n) (R+e*n) ∧
      m=plus (mass ys) (scale ((l*e:Nat):Int) (inc a)) ∧
      (H:Int)*detN a b≤height (mass ys) (inc b) ∧
      height (inc a) (mass ys)=height (inc a) m := by
  let D := detN a b
  obtain ⟨t,eq⟩ := along
  have tr := congrArg Prod.fst eq
  have tb := congrArg Prod.snd eq
  obtain ⟨k,k0,kH,cong,upper⟩ := lift_scaled (height (mass r) (inc b)) D e H t pos (by omega)
  let ys := r++List.replicate k.toNat a
  have mem : ∀ v∈ys, v∈Ds := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact rDs v h
    · exact (List.eq_of_mem_replicate h).symm ▸ ha
  have ym : mass ys=plus (mass r) (scale k (inc a)) := by
    simp only [ys,mass_append,mass_repeat,Int.toNat_of_nonneg k0]
  have hA : height (mass ys) (inc b)=height (mass r) (inc b)+k*D := by
    rw [ym,height_left_add,height_left_scale]
    rfl
  have sameB : height (inc a) (mass ys)=height (inc a) m := by
    have hi := congrArg (fun v : V => height (inc a) v) eq
    change height (inc a) (minus m (mass r))=height (inc a) (scale t (inc a)) at hi
    rw [height_sub,height_scale,height_self,Int.mul_zero] at hi
    rw [ym,height_add,height_scale,height_self,Int.mul_zero,Int.add_zero]
    omega
  have size : fee ys≤max ((H+e+B)*n) (R+e*n) := by
    rcases upper with low | small
    · have one : height (mass ys) (inc b)≤((H+e:Nat):Int)*detN a b := by
        rw [Int.ofNat_add]; change height (mass ys) (inc b)≤((H:Int)+e)*D
        omega
      have two : height (inc a) (mass ys)≤(B:Int)*detN a b := by rwa [sameB]
      exact Nat.le_trans (cramer_fee_bound a b ys n (H+e) B pos (all a ha) (all b hb) one two) (Nat.le_max_left _ _)
    · have paid := len_mass ys
      rw [ym,len_plus,len_scale,len_mass] at paid
      have la : len (inc a)≤(n:Int) := by
        have hh := all a ha
        simp only [len,inc]
        omega
      have ll : 0≤len (inc a) := by simp [len,inc]; omega
      have more := Int.mul_le_mul (show k≤(e:Int) by omega) la ll (by omega : 0≤(e:Int))
      have rF : (fee r:Int)≤R := by omega
      have up : (fee ys:Int)≤((R+e*n:Nat):Int) := by
        rw [Int.ofNat_add,Int.ofNat_mul]
        omega
      exact Nat.le_trans (Int.ofNat_le.mp up) (Nat.le_max_right _ _)
  obtain ⟨l,hl⟩ := cong
  have diff : minus m (mass ys)=scale (t-k) (inc a) := by
    rw [ym]
    apply Prod.ext
    · simp only [minus,plus,scale,Int.sub_mul] at tr ⊢
      omega
    · simp only [minus,plus,scale,Int.sub_mul] at tb ⊢
      omega
  have fd : len m=len (mass ys)+(t-k)*len (inc a) := by
    have oldEq : m=plus (mass ys) (scale (t-k) (inc a)) := by
      apply Prod.ext
      · have rr := congrArg Prod.fst diff
        simp only [minus,scale,plus] at rr ⊢
        omega
      · have rr := congrArg Prod.snd diff
        simp only [minus,scale,plus] at rr ⊢
        omega
    have ee := congrArg len oldEq
    change len m=len (plus (mass ys) (scale (t-k) (inc a))) at ee
    rwa [len_plus,len_scale] at ee
  have la0 : 0≤len (inc a) := by simp [len,inc]; omega
  have more : 0<t-k := by
    by_cases neg : 0<t-k
    · exact neg
    · have low : (t-k)*len (inc a)≤0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) la0
      have hh := len_mass ys
      have size' : (fee ys:Int)≤(max ((H+e+B)*n) (R+e*n):Nat) := by omega
      omega
  have l0 : 0≤l := by
    by_cases f : 0≤l
    · exact f
    · have h := Int.mul_nonneg (show 0≤(e:Int) by omega) (show 0≤-l by omega)
      rw [Int.mul_neg] at h
      omega
  refine ⟨ys,l.toNat,mem,size,?_,by change (H:Int)*D≤height (mass ys) (inc b); omega,sameB⟩
  rw [Int.ofNat_mul,Int.toNat_of_nonneg l0,Int.mul_comm l (e:Int),←hl]
  apply Prod.ext
  · have hr := congrArg Prod.fst diff
    simp only [minus,scale,plus] at hr ⊢
    omega
  · have hr := congrArg Prod.snd diff
    simp only [minus,scale,plus] at hr ⊢
    omega

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.one_direction_lift
