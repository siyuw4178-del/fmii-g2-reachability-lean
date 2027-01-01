import G2Jan01K2FiberAdjust

/-! W2's full two-variable short fiber lemma, including W2b's signed input
extension when genuine generators occur on both sides. The original
positive-semigroup hypothesis is retained for the one-sided case. -/
namespace ILR.G2Jan01.Fiber

private theorem anti_det (a c : G) : detN c a= -detN a c := by
  simp only [detN,height,inc]
  rw [Int.mul_comm (c.1:Int) (a.2:Int),Int.mul_comm (c.2:Int) (a.1:Int)]
  omega

private theorem det_sq_int (a b : G) (n : Nat) (p : 0<detN a b)
    (ha : a.1+a.2≤n) (hb : b.1+b.2≤n) : detN a b≤(n:Int)*n := by
  have le := det_fee_le_sq a b n p ha hb
  have e := Int.ofNat_le.mpr le
  rw [Int.ofNat_mul,Int.natAbs_of_nonneg (by omega : 0≤detN a b)] at e
  exact e

private theorem height_by_length (a : G) (n : Nat) (r : List G) (q : Int)
    (ha : a.1+a.2≤n) (bound : GenBudget n r) (small : (r.length:Int)≤q) :
    -q*((n:Int)*n)≤height (inc a) (mass r) ∧
      height (inc a) (mass r)≤q*((n:Int)*n) := by
  have B := gen_height_bound a n r ha bound
  have M := Int.mul_le_mul_of_nonneg_right small (Int.mul_nonneg (show 0≤(n:Int) by omega) (show 0≤(n:Int) by omega))
  simp only [Int.mul_assoc] at B
  rw [Int.neg_mul]
  omega

private theorem swapped_lattice {a b p : V} (h : InLattice a b p) : InLattice b a p := by
  obtain ⟨x,y,er,eb⟩ := h
  exact ⟨y,x,by rw [er,Int.add_comm],by rw [eb,Int.add_comm]⟩

/-- Correct one-sided case: original w is already a genuine generator sum,
so removal of finite-code blocks cannot increase its height. -/
theorem one_sided_fiber (Ds : List G) (a b : G) (n A : Nat)
    (all : GenBudget n Ds) (ha : a∈Ds) (hb : b∈Ds) (pos : 0<detN a b)
    (oneSide : ∀ c∈Ds, 0≤detN a c)
    (xs : List G) (members : ∀ c∈xs, c∈Ds)
    (H : height (inc a) (mass xs)≤((A:Int)*((n:Int)*n))*detN a b) :
    ∃ ys : List G, (∀ v∈ys, v∈Ds) ∧ fee ys≤(A+6)*n*n*n ∧
      Along (inc a) (minus (mass xs) (mass ys)) := by
  obtain ⟨r,del,rs,rr,dr,eq,lat⟩ := compress_residue a b pos xs
  have allR : ∀ v∈r, v∈Ds := fun _ h => members _ (rr _ h)
  have allD : ∀ v∈del, v∈Ds := fun _ h => members _ (dr _ h)
  have rsmall : r.length≤n*n := by
    have dd := det_fee_le_sq a b n pos (all a ha) (all b hb)
    omega
  have pD := height_nonnegative_mass a del (fun v hv=>oneSide v (allD v hv))
  have pR := height_nonnegative_mass a r (fun v hv=>oneSide v (allR v hv))
  have tall : height (inc a) (mass xs)=height (inc a) (mass r)+height (inc a) (mass del) := by rw [eq,height_add]
  have e : minus (mass xs) (mass r)=mass del := by
    rw [eq]
    apply Prod.ext <;> simp [plus,minus] <;> omega
  have lat' : InLattice (inc a) (inc b) (minus (mass xs) (mass r)) := by rwa [e]
  obtain ⟨k,s,wr,wb⟩ := lat'
  have nH := coefficient_height wr wb
  rw [e] at nH
  change height (inc a) (mass del)=s*detN a b at nH
  have s0 : 0≤s := by
    by_cases hf : 0≤s
    · exact hf
    · have t := Int.mul_lt_mul_of_pos_right (show s<0 by omega) pos
      rw [Int.zero_mul] at t
      omega
  have bound : s≤((A:Int)+1)*((n:Int)*n) := by
    have sA := Int.le_of_mul_le_mul_right (show s*detN a b≤((A:Int)*((n:Int)*n))*detN a b by omega) pos
    have n2z := Int.mul_nonneg (show 0≤(n:Int) by omega) (show 0≤(n:Int) by omega)
    rw [Int.add_mul,Int.one_mul]
    omega
  exact direct_fiber_finish Ds n A r a b (mass xs) k s all allR hb rsmall s0 bound wr wb

/-- W2b's crucial strengthened claim: signed input is legal when both
height signs occur among the actual original generators. -/
theorem two_sided_signed_fiber (Ds : List G) (a b c : G) (n A : Nat)
    (all : GenBudget n Ds) (ha : a∈Ds) (hb : b∈Ds) (hc : c∈Ds)
    (pos : 0<detN a b) (neg : detN a c<0)
    {w : V} (hw : Span Ds w)
    (H0 : 0≤height (inc a) w)
    (Hmax : height (inc a) w≤((A:Int)*((n:Int)*n))*detN a b) :
    ∃ ys : List G, (∀ v∈ys, v∈Ds) ∧ fee ys≤(A+6)*n*n*n ∧
      Along (inc a) (minus w (mass ys)) := by
  let D := detN a b
  let h := -detN a c
  let N := (n:Int)*n
  have N0 : 0≤N := Int.mul_nonneg (by omega) (by omega)
  have hpos : 0<h := by omega
  have hEq : detN c a=h := anti_det a c
  have caPos : 0<detN c a := by omega
  have Dn : D≤N := det_sq_int a b n pos (all a ha) (all b hb)
  have hn : h≤N := by
    rw [←hEq]
    exact det_sq_int c a n caPos (all c hc) (all a ha)
  change height (inc a) w≤(A:Int)*N*D at Hmax
  have Am : ((A:Int)+1)*N=(A:Int)*N+N := by simp [Int.add_mul]
  have feeA := all a ha
  by_cases small : D≤h
  · obtain ⟨r,rshort,rDs,diff⟩ := same_coset_short Ds a b pos hw
    have dAbs : ((detN a b).natAbs:Int)=D := Int.natAbs_of_nonneg (by omega)
    have rlen : (r.length:Int)≤D := by omega
    have rbnd : GenBudget n r := fun v hv => all v (rDs v hv)
    have HH : -D*N≤height (inc a) (mass r) ∧ height (inc a) (mass r)≤D*N := height_by_length a n r D feeA rbnd rlen
    rw [Int.neg_mul] at HH
    have rsmall : r.length≤n*n := Int.ofNat_le.mp (by rw [Int.ofNat_mul]; omega)
    obtain ⟨k,s,wr,wb⟩ := diff
    have he := coefficient_height wr wb
    rw [height_sub] at he
    change height (inc a) w-height (inc a) (mass r)=s*D at he
    have smax : s≤((A:Int)+1)*N := by
      apply Int.le_of_mul_le_mul_right (h:=pos)
      change s*D≤((A:Int)+1)*N*D
      rw [Am,Int.add_mul,Int.mul_comm N D]
      change height (inc a) w≤(A:Int)*N*D at Hmax
      omega
    have price : (-s)*D≤(((A:Int)+1)*N)*h := by
      rw [Int.neg_mul,Am,Int.add_mul]
      have dH := Int.mul_le_mul_of_nonneg_right small N0
      have AN0 : 0≤(A:Int)*N := Int.mul_nonneg (by omega) N0
      have hA := Int.mul_nonneg AN0 (by omega : 0≤h)
      rw [Int.mul_comm h N] at dH
      omega
    obtain ⟨l,l0,lD,period⟩ := order_witness a b pos (inc c)
    obtain ⟨k₂,t,cr,cb⟩ := period
    have lh : (l:Int)≤D := by omega
    have eh := coefficient_height cr cb
    rw [height_scale] at eh
    change (l:Int)*detN a c=t*D at eh
    have e : (-t)*D=(l:Int)*h := by
      rw [Int.neg_mul,show h= -detN a c from rfl,Int.mul_neg]
      omega
    exact adjust_short_rep Ds n A r a b c w k s k₂ t l D h all rDs hb hc
      rsmall l0 lh pos hpos Dn hn e smax price wr wb cr cb
  · obtain ⟨r,rshort,rDs,diff⟩ := same_coset_short Ds c a caPos hw
    have dAbs : ((detN c a).natAbs:Int)=h := by rw [Int.natAbs_of_nonneg (by omega),hEq]
    have rlen : (r.length:Int)≤h := by omega
    have rbnd : GenBudget n r := fun v hv => all v (rDs v hv)
    have HH : -h*N≤height (inc a) (mass r) ∧ height (inc a) (mass r)≤h*N := height_by_length a n r h feeA rbnd rlen
    rw [Int.neg_mul] at HH
    have rsmall : r.length≤n*n := Int.ofNat_le.mp (by rw [Int.ofNat_mul]; omega)
    obtain ⟨k,s,wr,wb⟩ := swapped_lattice diff
    have he := coefficient_height wr wb
    rw [height_sub] at he
    change height (inc a) w-height (inc a) (mass r)=s*detN a c at he
    rw [show detN a c= -h by dsimp [h]; omega,Int.mul_neg] at he
    have smax : s≤((A:Int)+1)*N := by
      have le := Int.le_of_mul_le_mul_right (show s*h≤N*h by
        rw [Int.mul_comm N h]; omega) hpos
      rw [Am]
      have nn := Int.mul_nonneg (show 0≤(A:Int) by omega) N0
      omega
    have price : (-s)*h≤(((A:Int)+1)*N)*D := by
      rw [Int.neg_mul,Am,Int.add_mul]
      have hD := Int.mul_le_mul_of_nonneg_right (show h≤D by omega) N0
      change height (inc a) w≤(A:Int)*N*D at Hmax
      rw [Int.mul_comm D N] at hD
      omega
    obtain ⟨l,l0,lD,period⟩ := order_witness c a caPos (inc b)
    obtain ⟨k₂,t,cr,cb⟩ := swapped_lattice period
    have lh : (l:Int)≤h := by omega
    have eh := coefficient_height cr cb
    rw [height_scale] at eh
    change (l:Int)*D=t*detN a c at eh
    rw [show detN a c= -h by dsimp [h]; omega,Int.mul_neg] at eh
    have e : (-t)*h=(l:Int)*D := by rw [Int.neg_mul]; omega
    exact adjust_short_rep Ds n A r a c b w k s k₂ t l h D all rDs hc hb
      rsmall l0 lh hpos pos hn Dn e smax price wr wb cr cb

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.one_sided_fiber
#print axioms ILR.G2Jan01.Fiber.two_sided_signed_fiber
