import G2Jan01K2FiberBudget

/-! Complete integral correction of a short residue representative. This
separates genuine positive generators from signed auxiliary coefficients. -/
namespace ILR.G2Jan01.Fiber

def Along (a p : V) : Prop := ∃ z : Int, p=scale z a

private theorem repeat_members {Ds : List G} {c : G} (hc : c∈Ds) (q : Nat) :
    ∀ v∈List.replicate q c, v∈Ds := by
  intro v hv
  exact (List.eq_of_mem_replicate hv).symm ▸ hc

/-- Every correction output really is an original generator list, and its
length bound is converted to the exact sum of physical generator fees. -/
private theorem finish_fee (Ds : List G) (n A : Nat) (ret : List G) (b c : G)
    (all : GenBudget n Ds) (rDs : ∀ v∈ret, v∈Ds) (hb : b∈Ds) (hc : c∈Ds)
    (nb nc : Nat) (cost : ret.length+nc+nb≤(A+6)*n*n) :
    (∀ v∈ret++List.replicate nc c++List.replicate nb b, v∈Ds) ∧
      fee (ret++List.replicate nc c++List.replicate nb b)≤(A+6)*n*n*n := by
  have member : ∀ v∈ret++List.replicate nc c++List.replicate nb b, v∈Ds := by
    intro v mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with left | right
      · exact rDs v left
      · exact repeat_members hc nc v right
    · exact repeat_members hb nb v right
  refine ⟨member,?_⟩
  have e := fee_le_length n _ (fun v hv => all v (member v hv))
  simp only [List.length_append,List.length_replicate] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right n cost)

/-- If s is the second lattice coordinate and happens to be nonnegative,
there is an immediate physical correction with s copies of b. -/
theorem direct_fiber_finish (Ds : List G) (n A : Nat) (r : List G) (a b : G)
    (w : V) (k s : Int) (all : GenBudget n Ds) (rDs : ∀ v∈r, v∈Ds) (hb : b∈Ds)
    (rsmall : r.length≤n*n) (s0 : 0≤s) (smax : s≤((A:Int)+1)*((n:Int)*n))
    (wr : (minus w (mass r)).1=k*(inc a).1+s*(inc b).1)
    (wb : (minus w (mass r)).2=k*(inc a).2+s*(inc b).2) :
    ∃ ys : List G, (∀ v∈ys, v∈Ds) ∧ fee ys≤(A+6)*n*n*n ∧
      Along (inc a) (minus w (mass ys)) := by
  let ys := r++List.replicate s.toNat b
  have castS := Int.toNat_of_nonneg s0
  have rcast : (r.length:Int)≤(n:Int)*n := by exact_mod_cast rsmall
  have icost : (r.length:Int)+(s.toNat:Int)≤((A:Int)+6)*n*n := by
    rw [castS,Int.mul_assoc]
    have sn : 0≤(n:Int)*n := Int.mul_nonneg (by omega) (by omega)
    rw [Int.add_mul] at smax ⊢
    omega
  have cost : r.length+s.toNat≤(A+6)*n*n := Int.ofNat_le.mp (by
    simp only [Int.ofNat_add,Int.ofNat_mul]
    exact icost)
  have data := finish_fee Ds n A r b b all rDs hb hb s.toNat 0 (by simpa using cost)
  refine ⟨ys,by simpa [ys] using data.1,by simpa [ys] using data.2, k,?_⟩
  rw [show ys=r++List.replicate s.toNat b from rfl,mass_append,mass_repeat,castS]
  apply Prod.ext <;> simp only [minus,plus,scale] at wr wb ⊢ <;> omega

/-- Algebraic conclusion of the nontrivial correction. The signed lattice
equalities prove an *integer* multiple of a, not merely a parallel vector. -/
theorem corrected_exact
    (w : V) (a b c : G) (r : List G) (k s k₂ e l j : Int)
    (wr : (minus w (mass r)).1=k*(inc a).1+s*(inc b).1)
    (wb : (minus w (mass r)).2=k*(inc a).2+s*(inc b).2)
    (cr : l*(inc c).1=k₂*(inc a).1-e*(inc b).1)
    (cb : l*(inc c).2=k₂*(inc a).2-e*(inc b).2)
    (j0 : 0≤j*l) (b0 : 0≤s+j*e) :
    Along (inc a) (minus w (mass (r++List.replicate (j*l).toNat c++List.replicate (s+j*e).toNat b))) := by
  refine ⟨k-j*k₂,?_⟩
  rw [mass_append,mass_append,mass_repeat,mass_repeat,
    Int.toNat_of_nonneg j0,Int.toNat_of_nonneg b0]
  have er : (j*l)*(inc c).1=(j*k₂)*(inc a).1-(j*e)*(inc b).1 := by
    rw [Int.mul_assoc,cr,Int.mul_sub,←Int.mul_assoc,←Int.mul_assoc]
  have eb : (j*l)*(inc c).2=(j*k₂)*(inc a).2-(j*e)*(inc b).2 := by
    rw [Int.mul_assoc,cb,Int.mul_sub,←Int.mul_assoc,←Int.mul_assoc]
  apply Prod.ext
  · simp only [minus,plus,scale,Int.add_mul,Int.sub_mul] at wr ⊢
    omega
  · simp only [minus,plus,scale,Int.add_mul,Int.sub_mul] at wb ⊢
    omega

/-- Abstracting the two choices of the smaller determinant. All integer
price assumptions are spelled out and verified in the next theorem. -/
theorem adjust_short_rep (Ds : List G) (n A : Nat) (r : List G) (a b c : G)
    (w : V) (k s k₂ t : Int) (l : Nat) (q h : Int)
    (all : GenBudget n Ds) (rDs : ∀ v∈r, v∈Ds) (hb : b∈Ds) (hc : c∈Ds)
    (rsmall : r.length≤n*n) (l0 : 0<l) (lq : (l:Int)≤q)
    (qp : 0<q) (hp : 0<h) (qn : q≤(n:Int)*n) (hn : h≤(n:Int)*n)
    (eq : (-t)*q=(l:Int)*h)
    (smax : s≤((A:Int)+1)*((n:Int)*n))
    (price : (-s)*q≤(((A:Int)+1)*((n:Int)*n))*h)
    (wr : (minus w (mass r)).1=k*(inc a).1+s*(inc b).1)
    (wb : (minus w (mass r)).2=k*(inc a).2+s*(inc b).2)
    (cr : (l:Int)*(inc c).1=k₂*(inc a).1+t*(inc b).1)
    (cb : (l:Int)*(inc c).2=k₂*(inc a).2+t*(inc b).2) :
    ∃ ys : List G, (∀ v∈ys, v∈Ds) ∧ fee ys≤(A+6)*n*n*n ∧
      Along (inc a) (minus w (mass ys)) := by
  by_cases s0 : 0≤s
  · exact direct_fiber_finish Ds n A r a b w k s all rDs hb rsmall s0 smax wr wb
  · let e := -t
    have eqe : e*q=(l:Int)*h := eq
    have ep : 0<e := by
      have plus := Int.mul_pos (show 0<(l:Int) by omega) hp
      by_cases neg : e≤0
      · have no := Int.mul_nonpos_of_nonpos_of_nonneg neg (by omega : 0≤q)
        omega
      · omega
    have eh : e≤h := by
      have h2 := Int.mul_le_mul_of_nonneg_right lq (by omega : 0≤h)
      rw [←eqe,Int.mul_comm q h] at h2
      exact Int.le_of_mul_le_mul_right h2 qp
    obtain ⟨j,j0,b0,bound,jpay⟩ :=
      batch_correction s e l q h (((A:Int)+1)*((n:Int)*n)) (by omega) ep qp hp eqe price
    let nc := (j*(l:Int)).toNat
    let nb := (s+j*e).toNat
    have jL0 : 0≤j*(l:Int) := Int.mul_nonneg j0 (by omega)
    have cnc : (nc:Int)=j*(l:Int) := Int.toNat_of_nonneg jL0
    have cnb : (nb:Int)=s+j*e := Int.toNat_of_nonneg b0
    have rr : (r.length:Int)≤(n:Int)*n := by exact_mod_cast rsmall
    have costZ : (r.length:Int)+nc+nb≤((A:Int)+6)*n*n := by
      rw [cnc,cnb,Int.mul_assoc]
      have n2z : 0≤(n:Int)*n := Int.mul_nonneg (by omega) (by omega)
      rw [Int.add_mul] at jpay ⊢
      omega
    have cost : r.length+nc+nb≤(A+6)*n*n := Int.ofNat_le.mp (by
      simp only [Int.ofNat_add,Int.ofNat_mul]
      exact costZ)
    obtain ⟨members,fee⟩ := finish_fee Ds n A r b c all rDs hb hc nb nc cost
    refine ⟨r++List.replicate nc c++List.replicate nb b,members,fee,?_⟩
    apply corrected_exact w a b c r k s k₂ e l j wr wb
    · simpa [e,Int.neg_mul] using cr
    · simpa [e,Int.neg_mul] using cb
    · exact jL0
    · exact b0

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.corrected_exact
#print axioms ILR.G2Jan01.Fiber.direct_fiber_finish
#print axioms ILR.G2Jan01.Fiber.adjust_short_rep
