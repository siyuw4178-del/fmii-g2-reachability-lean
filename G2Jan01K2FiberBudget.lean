import G2Jan01K2FiberResidue

/-! Quantitative minimum-group correction for the actual integer W2 fibers.
All coefficients and the overshoot are integral; division is Euclidean. -/
namespace ILR.G2Jan01.Fiber

theorem batch_correction (s e l q h B : Int)
    (sneg : s<0) (ePos : 0<e) (qPos : 0<q) (hPos : 0<h)
    (eq : e*q=l*h) (price : (-s)*q≤B*h) :
    ∃ j : Int, 0≤j ∧ 0≤s+j*e ∧ s+j*e<e ∧ j*l≤B+l := by
  let j := (-s+e-1)/e
  let r := (-s+e-1)%e
  have r0 : 0≤r := Int.emod_nonneg _ (by omega)
  have re : r<e := Int.emod_lt_of_pos _ ePos
  have qeq : r+j*e= -s+e-1 := Int.emod_add_ediv' _ _
  have j0 : 0≤j := Int.ediv_nonneg (by omega) (by omega)
  have hi : j*e< -s+e := by omega
  have eq' := Int.mul_lt_mul_of_pos_right hi qPos
  rw [Int.mul_assoc,Int.add_mul,eq] at eq'
  have under : j*(l*h)<B*h+l*h := by omega
  rw [←Int.mul_assoc,←Int.add_mul] at under
  have paid : j*l≤B+l := by
    by_cases hle : j*l≤B+l
    · exact hle
    · have reverse := Int.mul_le_mul_of_nonneg_right (show B+l≤j*l by omega) (by omega : 0≤h)
      omega
  exact ⟨j,j0,by omega,by omega,paid⟩

def GenBudget (n : Nat) (Ds : List G) : Prop := ∀ x∈Ds, x.1+x.2≤n

def fee (xs : List G) : Nat := (parikhSum xs).1+(parikhSum xs).2

theorem fee_le_length (n : Nat) (xs : List G) (bound : GenBudget n xs) :
    fee xs≤xs.length*n := by
  induction xs with
  | nil => simp [fee,parikhSum]
  | cons c cs ih =>
    have cc := bound c (by simp)
    have rr := ih (fun x h => bound x (List.mem_cons_of_mem _ h))
    simp only [fee,parikhSum] at rr ⊢
    simp only [List.length_cons,Nat.succ_mul]
    omega

theorem mass_bounds (xs : List G) (n : Nat) (bound : GenBudget n xs) :
    0≤(mass xs).1 ∧ 0≤(mass xs).2 ∧ (mass xs).1≤(xs.length:Int)*n ∧
      (mass xs).2≤(xs.length:Int)*n := by
  have p := fee_le_length n xs bound
  have h : ((fee xs:Nat):Int)≤((xs.length*n:Nat):Int) := Int.ofNat_le.mpr p
  simp only [fee,Int.ofNat_mul,Int.ofNat_add] at h
  simp only [mass,inc]
  omega

theorem gen_height_bound (a : G) (n : Nat) (xs : List G)
    (ha : a.1+a.2≤n) (bound : GenBudget n xs) :
    -((xs.length:Int)*n*n)≤height (inc a) (mass xs) ∧
      height (inc a) (mass xs)≤(xs.length:Int)*n*n := by
  obtain ⟨r0,b0,r1,b1⟩ := mass_bounds xs n bound
  have m1 := Int.mul_le_mul (show (a.1:Int)≤n by omega) b1 b0 (by omega : 0≤(n:Int))
  have m2 := Int.mul_le_mul (show (a.2:Int)≤n by omega) r1 r0 (by omega : 0≤(n:Int))
  have p1 := Int.mul_nonneg (show 0≤(a.1:Int) by omega) b0
  have p2 := Int.mul_nonneg (show 0≤(a.2:Int) by omega) r0
  simp only [inc,height]
  rw [Int.mul_comm (n:Int) ((xs.length:Int)*n)] at m1 m2
  omega

theorem height_nonnegative_mass (a : G) (xs : List G)
    (h : ∀ x∈xs, 0≤height (inc a) (inc x)) : 0≤height (inc a) (mass xs) := by
  induction xs with
  | nil => simp [mass,parikhSum,inc,height]
  | cons c cs ih =>
    have cc := h c (by simp)
    have rr := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have eq : c::cs=[c]++cs := rfl
    rw [eq,mass_append,mass_single,height_add]
    omega

theorem same_coset_short (Ds : List G) (a b : G) (pos : 0<detN a b)
    {w : V} (hw : Span Ds w) :
    ∃ r : List G, r.length<(detN a b).natAbs ∧ (∀ c∈r, c∈Ds) ∧
      InLattice (inc a) (inc b) (minus w (mass r)) := by
  obtain ⟨long,all,old⟩ := span_nonnegative_mod Ds a b pos hw
  obtain ⟨r,del,short,hr,hd,eq,lat⟩ := compress_residue a b pos long
  refine ⟨r,short,fun _ h =>all _ (hr _ h),?_⟩
  have full := lattice_add old lat
  have e : minus w (mass r)=plus (minus w (mass long)) (mass del) := by
    have er := congrArg Prod.fst eq
    have eb := congrArg Prod.snd eq
    simp only [plus] at er eb
    apply Prod.ext <;> simp only [plus,minus] <;> omega
  rwa [e]

theorem short_height_bound (a b : G) (n : Nat) (xs : List G)
    (pos : 0<detN a b) (ha : a.1+a.2≤n)
    (short : xs.length<(detN a b).natAbs) (bound : GenBudget n xs) :
    -(detN a b)*((n:Int)*n)≤height (inc a) (mass xs) ∧
      height (inc a) (mass xs)≤detN a b*((n:Int)*n) := by
  have abs := Int.natAbs_of_nonneg (show 0≤detN a b by omega)
  have nl : (xs.length:Int)≤detN a b := by omega
  have n2z : 0≤(n:Int)*n := Int.mul_nonneg (by omega) (by omega)
  have m := Int.mul_le_mul_of_nonneg_right nl n2z
  have hb := gen_height_bound a n xs ha bound
  simp only [Int.mul_assoc] at hb
  simp only [Int.neg_mul]
  omega

theorem det_fee_le_sq (a b : G) (n : Nat)
    (pos : 0<detN a b) (ha : a.1+a.2≤n) (hb : b.1+b.2≤n) :
    (detN a b).natAbs≤n*n := by
  exact determinant_budget a.1 a.2 b.1 b.2 n pos ha hb

/-- Integral height equality determines the exact coefficient of the
second real generator and does not merely assert a parallel direction. -/
theorem coefficient_height {a b p : V} {k l : Int}
    (pr : p.1=k*a.1+l*b.1) (pb : p.2=k*a.2+l*b.2) :
    height a p=l*height a b := inLattice_height pr pb

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.batch_correction
#print axioms ILR.G2Jan01.Fiber.fee_le_length
#print axioms ILR.G2Jan01.Fiber.same_coset_short
#print axioms ILR.G2Jan01.Fiber.short_height_bound
