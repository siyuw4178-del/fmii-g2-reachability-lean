import G2Jan01K2FiberNeighbors

/-! The actual positive-semigroup two-direction trim of W2/W2b §3.1.
The input may be only an original signed lattice point (W2b). The output
is a true original generator list, not assumed lattice saturation. -/
namespace ILR.G2Jan01.Fiber

theorem height_left_add (x y b : V) : height (plus x y) b=height x b+height y b := by
  simp only [height,plus,Int.add_mul]
  omega
theorem height_left_sub (x y b : V) : height (minus x y) b=height x b-height y b := by
  simp only [height,minus,Int.sub_mul]
  omega
theorem height_left_scale (x b : V) (k : Int) : height (scale k x) b=k*height x b := by
  simp only [height,scale,Int.mul_assoc,Int.mul_sub]
theorem len_mass (xs : List G) : len (mass xs)=(fee xs:Int) := by
  simp [len,mass,inc,fee,Int.ofNat_add]
theorem len_positive_scale (x y p : V) :
    height x y*len p=height p y*len x+height x p*len y := by
  simp only [height,len,Int.mul_add,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm,Int.mul_comm,Int.mul_sub]
  omega

/-- If Cramer-scaled coordinates have nonnegative upper bounds, the paid
length of the original generated point has the expected scaled fee. -/
theorem cramer_fee_bound (a b : G) (ys : List G) (n HA HB : Nat)
    (pos : 0<detN a b) (ha : a.1+a.2≤n) (hb : b.1+b.2≤n)
    (aH : height (mass ys) (inc b)≤(HA:Int)*detN a b)
    (bH : height (inc a) (mass ys)≤(HB:Int)*detN a b) :
    fee ys≤(HA+HB)*n := by
  have identity := len_positive_scale (inc a) (inc b) (mass ys)
  rw [len_mass] at identity
  change detN a b*(fee ys:Int)=_ at identity
  have la : len (inc a)≤(n:Int) := by simp [len,inc]; omega
  have lb : len (inc b)≤(n:Int) := by simp [len,inc]; omega
  have la0 : 0≤len (inc a) := by simp [len,inc]; omega
  have lb0 : 0≤len (inc b) := by simp [len,inc]; omega
  have D0 : 0≤detN a b := by omega
  have one := Int.mul_le_mul aH la la0 (Int.mul_nonneg (by omega) D0)
  have two := Int.mul_le_mul bH lb lb0 (Int.mul_nonneg (by omega) D0)
  have e1 : (HA:Int)*detN a b*n=((HA:Int)*n)*detN a b := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have e2 : (HB:Int)*detN a b*n=((HB:Int)*n)*detN a b := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  rw [e1] at one
  rw [e2] at two
  have fin : (fee ys:Int)*detN a b≤(((HA:Int)+(HB:Int))*n)*detN a b := by
    rw [Int.add_mul,Int.add_mul,Int.mul_comm (fee ys:Int) (detN a b)]
    omega
  have cmp := Int.le_of_mul_le_mul_right fin pos
  exact Int.ofNat_le.mp (by simpa only [Int.ofNat_mul,Int.ofNat_add] using cmp)

private theorem height_bounds_on_short (a b : G) (n : Nat) (rs : List G)
    (pos : 0<detN a b) (hnA : a.1+a.2≤n) (hnB : b.1+b.2≤n)
    (small : rs.length<(detN a b).natAbs) (gen : GenBudget n rs) :
    height (mass rs) (inc b)≤detN a b*((n:Int)*n) ∧
      height (inc a) (mass rs)≤detN a b*((n:Int)*n) := by
  have sec := (short_height_bound a b n rs pos hnA small gen).2
  have first := (gen_height_bound b n rs hnB gen).1
  have h := height_antisymm (mass rs) (inc b)
  have e := Int.natAbs_of_nonneg (show 0≤detN a b by omega)
  have l : (rs.length:Int)≤detN a b := by omega
  have n2 : 0≤(n:Int)*n := Int.mul_nonneg (by omega) (by omega)
  have m := Int.mul_le_mul_of_nonneg_right l n2
  rw [Int.mul_assoc] at first
  exact ⟨by omega,sec⟩

/-- Trim two scaled basis coefficients with independent actual period
multipliers eA,eB. Every paid increment remaining in the result is a
nonnegative whole original turn. -/
theorem two_direction_trim (Ds : List G) (a b : G) (n H eA eB : Nat)
    (all : GenBudget n Ds) (ha : a∈Ds) (hb : b∈Ds)
    (pos : 0<detN a b) (EA : 0<eA) (EB : 0<eB) (HH : n*n≤H)
    {m : V} (hm : Span Ds m)
    (aH : (H:Int)*detN a b≤height m (inc b))
    (bH : (H:Int)*detN a b≤height (inc a) m) :
    ∃ ys : List G, ∃ k l : Nat, (∀ v∈ys, v∈Ds) ∧
     fee ys≤(H+eA+(H+eB))*n ∧
     m=plus (mass ys) (plus (scale ((k*eA:Nat):Int) (inc a))
                           (scale ((l*eB:Nat):Int) (inc b))) ∧
     (H:Int)*detN a b≤height (mass ys) (inc b) ∧
     (H:Int)*detN a b≤height (inc a) (mass ys) := by
  let D := detN a b
  obtain ⟨r,rs,rDs,lat⟩ := same_coset_short Ds a b pos hm
  obtain ⟨x,y,rx,ry⟩ := lat
  have rBound : GenBudget n r := fun v hv => all v (rDs v hv)
  obtain ⟨rA,rB⟩ := height_bounds_on_short a b n r pos (all a ha) (all b hb) rs rBound
  have dif : minus m (mass r)=plus (scale x (inc a)) (scale y (inc b)) := Prod.ext rx ry
  have e1 := congrArg (fun p : V => height p (inc b)) dif
  change height (minus m (mass r)) (inc b)=height (plus (scale x (inc a)) (scale y (inc b))) (inc b) at e1
  rw [height_left_sub,height_left_add,height_left_scale,height_left_scale,height_self,Int.mul_zero,Int.add_zero] at e1
  change height m (inc b)-height (mass r) (inc b)=x*D at e1
  have e2 := congrArg (fun p : V => height (inc a) p) dif
  change height (inc a) (minus m (mass r))=height (inc a) (plus (scale x (inc a)) (scale y (inc b))) at e2
  rw [height_sub,height_add,height_scale,height_scale,height_self,Int.mul_zero,Int.zero_add] at e2
  change height (inc a) m-height (inc a) (mass r)=y*D at e2
  obtain ⟨k,k0,klo,khi⟩ := trim_scaled (height m (inc b)) D eA H pos (by omega) aH
  obtain ⟨l,l0,llo,lhi⟩ := trim_scaled (height (inc a) m) D eB H pos (by omega) bH
  let X := x-k*(eA:Int)
  let Y := y-l*(eB:Int)
  have hcast : (n:Int)*n≤H := by exact_mod_cast HH
  have Hcomp := Int.mul_le_mul_of_nonneg_left hcast (show 0≤D by omega)
  rw [Int.mul_comm D (H:Int)] at Hcomp
  change D*((n:Int)*n) ≤ (H:Int)*D at Hcomp
  have XX : X*D=height m (inc b)-k*((eA:Int)*D)-height (mass r) (inc b) := by
    simp only [X,Int.sub_mul,Int.mul_assoc]
    omega
  have YY : Y*D=height (inc a) m-l*((eB:Int)*D)-height (inc a) (mass r) := by
    simp only [Y,Int.sub_mul,Int.mul_assoc]
    omega
  have X0 : 0≤X := by
    apply Int.le_of_mul_le_mul_right (h:=pos)
    rw [Int.zero_mul,XX]
    change height (mass r) (inc b)≤D*((n:Int)*n) at rA
    omega
  have Y0 : 0≤Y := by
    apply Int.le_of_mul_le_mul_right (h:=pos)
    rw [Int.zero_mul,YY]
    change height (inc a) (mass r)≤D*((n:Int)*n) at rB
    omega
  let ys := r++List.replicate X.toNat a++List.replicate Y.toNat b
  have mem : ∀ v∈ys, v∈Ds := by
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · rcases List.mem_append.mp left with first | second
      · exact rDs v first
      · exact (List.eq_of_mem_replicate second).symm ▸ ha
    · exact (List.eq_of_mem_replicate right).symm ▸ hb
  have ymass : mass ys=plus (plus (mass r) (scale X (inc a))) (scale Y (inc b)) := by
    simp only [ys,mass_append,mass_repeat,Int.toNat_of_nonneg X0,Int.toNat_of_nonneg Y0]
  have yA : height (mass ys) (inc b)=height m (inc b)-k*((eA:Int)*D) := by
    rw [ymass,height_left_add,height_left_add,height_left_scale,height_left_scale,height_self,Int.mul_zero,Int.add_zero]
    change height (mass r) (inc b)+X*D=_
    rw [XX]
    omega
  have yB : height (inc a) (mass ys)=height (inc a) m-l*((eB:Int)*D) := by
    rw [ymass,height_add,height_add,height_scale,height_scale,height_self,Int.mul_zero,Int.add_zero]
    change height (inc a) (mass r)+Y*D=_
    rw [YY]
    omega
  have ap : 0≤height (mass ys) (inc b) := by
    have z := Int.mul_nonneg (show 0≤(H:Int) by omega) (show 0≤D by omega)
    omega
  have bp : 0≤height (inc a) (mass ys) := by
    have z := Int.mul_nonneg (show 0≤(H:Int) by omega) (show 0≤D by omega)
    omega
  have size : fee ys≤(H+eA+(H+eB))*n := cramer_fee_bound a b ys n (H+eA) (H+eB)
    pos (all a ha) (all b hb)
      (by rw [Int.ofNat_add]; change height (mass ys) (inc b)≤((H:Int)+eA)*D; omega)
      (by rw [Int.ofNat_add]; change height (inc a) (mass ys)≤((H:Int)+eB)*D; omega)
  refine ⟨ys,k.toNat,l.toNat,mem,size,?_,by change (H:Int)*D≤height (mass ys) (inc b); omega,
    by change (H:Int)*D≤height (inc a) (mass ys); omega⟩
  rw [ymass,Int.ofNat_mul,Int.ofNat_mul,Int.toNat_of_nonneg k0,Int.toNat_of_nonneg l0]
  apply Prod.ext
  · simp only [plus,scale,X,Y,Int.sub_mul,Int.mul_assoc] at rx ⊢
    simp only [minus] at rx
    omega
  · simp only [plus,scale,X,Y,Int.sub_mul,Int.mul_assoc] at ry ⊢
    simp only [minus] at ry
    omega

end ILR.G2Jan01.Fiber

#print axioms ILR.G2Jan01.Fiber.cramer_fee_bound
#print axioms ILR.G2Jan01.Fiber.two_direction_trim
