import Lean

/-!
G2 W1 §4 arithmetic gate: the actual pair of cycle vectors (a,1),(r,b)
in the true permitted slot rectangle. The proof signs both Cramer
coefficients, includes r=0, and needs no primality or limiting assumptions.
-/
namespace ILR.G2Gate

def Paid (a b r q T : Int) : Prop :=
  ∃ x y k l : Int, 0 ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b ∧
    ¬ q ∣ a*y-x ∧ 0≤k ∧ 0≤l ∧ T-x=a*k+r*l ∧ T-y=k+b*l

/-- All q residue classes are realized by a real marked slot (x,y).
The supplied shift is a real multiple of q, not a congruence oracle. -/
theorem slotCover {a b q s : Int} (apos : 0<a) (qp : 0<q) (wide : q≤a*b) :
    ∃ x y l : Int, 0≤x ∧ x<a ∧ 0≤y ∧ y<b ∧ s-(a*y-x)=q*l := by
  let h := s+a-1
  let z := h%q
  let y := z/a
  let x := a-1-z%a
  let l := h/q
  have zpos : 0≤z := Int.emod_nonneg _ (by omega)
  have zlt : z<q := Int.emod_lt_of_pos _ qp
  have xp := Int.emod_nonneg z (by omega : a≠0)
  have xl := Int.emod_lt_of_pos z apos
  have ylo : 0≤y := Int.ediv_nonneg zpos (by omega)
  have yhi : y < b := Int.ediv_lt_of_lt_mul apos (by rw [Int.mul_comm b a]; omega)
  have hx : z%a + a*y = z := Int.emod_add_ediv z a
  have hz : z+q*l=h := Int.emod_add_ediv h q
  refine ⟨x,y,l,by dsimp [x]; omega,by dsimp [x]; omega,ylo,yhi,?_⟩
  dsimp [x]
  have eh : h=s+a-1 := rfl
  omega

private theorem forward {a b r q T : Int} (det : q=a*b-r) (f : Paid a b r q T) :
    ¬ q ∣ (a-1)*T := by
  obtain ⟨x,y,k,l,_,_,_,_,forbid,_,_,red,blue⟩ := f
  have abl := congrArg (fun z => a*z) blue
  change a*(T-y)=a*(k+b*l) at abl
  have eq : q*l=(a-1)*T-(a*y-x) := by
    rw [det]
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,Int.one_mul] at abl ⊢
    omega
  intro bad
  have div : q ∣ (a-1)*T-(a*y-x) := ⟨l,eq.symm⟩
  have rest := Int.dvd_sub bad div
  have yz : (a-1)*T-((a-1)*T-(a*y-x))=a*y-x := by omega
  rw [yz] at rest
  exact forbid rest

private theorem sameResidue {q A B l : Int} (eq : A-B=q*l) (nodvd : ¬q∣A) :
    ¬q∣B := by
  intro div
  have mul : q∣A-B := ⟨l,eq⟩
  have sum := Int.dvd_add mul div
  have e : A-B+B=A := by omega
  rw [e] at sum
  exact nodvd sum

theorem saturationGate {a b r q T : Int}
    (ha : 2≤a) (hr : 0≤r) (rb : r<b)
    (det : q=a*b-r) (qp : 0<q) (sat : a*b≤T) :
    Paid a b r q T ↔ ¬q∣(a-1)*T := by
  constructor
  · exact forward det
  · intro allowed
    obtain ⟨x,y,l,x0,xa,y0,yb,eq⟩ :=
      slotCover (by omega : 0<a) qp (by omega : q≤a*b) (s:=(a-1)*T)
    have slotAllowed := sameResidue eq allowed
    let k := T-y-b*l
    have blue : T-y=k+b*l := by dsimp [k]; omega
    have red : T-x=a*k+r*l := by
      rw [det] at eq
      dsimp [k]
      simp only [Int.mul_sub,Int.mul_assoc,Int.sub_mul,Int.one_mul] at eq ⊢
      omega
    have qL : 0≤q*l := by
      rw [← eq]
      have s0 : 0≤a*b := Int.mul_nonneg (by omega) (by omega)
      have h1 : a*y≤a*(b-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : a*(b-1)≤(a-1)*(a*b) := by
        have w1 : b≤a*b := by
          simpa only [Int.one_mul] using (Int.mul_le_mul_of_nonneg_right (by omega : 1≤a) (by omega : 0≤b))
        have w2 : a*b ≤ (a-1)*(a*b) := by
          simpa only [Int.one_mul] using (Int.mul_le_mul_of_nonneg_right (by omega : 1≤a-1) s0)
        simp only [Int.mul_sub,Int.mul_one] at ⊢
        omega
      have h3 := Int.mul_le_mul_of_nonneg_left sat (by omega : 0≤a-1)
      omega
    have l0 : 0≤l := by
      by_cases h : 0≤l
      · exact h
      · have lt := Int.mul_lt_mul_of_pos_left (by omega : l<0) qp
        simp only [Int.mul_zero] at lt
        omega
    have bTimes := congrArg (fun z : Int => b*z) red
    have rTimes := congrArg (fun z : Int => r*z) blue
    change b*(T-x)=b*(a*k+r*l) at bTimes
    change r*(T-y)=r*(k+b*l) at rTimes
    have qK : q*k=(b-r)*T-b*x+r*y := by
      rw [det]
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at bTimes rTimes ⊢
      omega
    have qq : 0≤q*k := by
      rw [qK]
      have s0 : 0≤a*b := Int.mul_nonneg (by omega) (by omega)
      have axial := Int.mul_le_mul_of_nonneg_right (by omega : (1:Int)≤b-r) (by omega : 0≤T)
      have slot := Int.mul_le_mul_of_nonneg_left (by omega : x≤a) (by omega : 0≤b)
      have yr := Int.mul_nonneg hr y0
      rw [Int.one_mul] at axial
      rw [Int.mul_comm b a] at slot
      omega
    have k0 : 0≤k := by
      by_cases h : 0≤k
      · exact h
      · have lt := Int.mul_lt_mul_of_pos_left (by omega : k<0) qp
        simp only [Int.mul_zero] at lt
        omega
    exact ⟨x,y,k,l,x0,xa,y0,yb,slotAllowed,k0,l0,red,blue⟩


/-- The exact surviving modulus after gcd reduction, also when a is not
coprime to q. -/
def effective (q a : Nat) : Nat := q / Nat.gcd q (a-1)

theorem effective_iff {q a T : Nat} (qp : 0<q) :
    effective q a ∣ T ↔ q ∣ (a-1)*T := by
  let d := Nat.gcd q (a-1)
  have dpos : 0<d := Nat.gcd_pos_of_pos_left _ qp
  have exactQ : d*(q/d)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have iff : q ∣ d*T ↔ q ∣ (a-1)*T := Nat.dvd_gcd_mul_iff_dvd_mul
  rw [← iff]
  constructor
  · intro e
    have eps := Nat.mul_dvd_mul_left d e
    change d*(q/d) ∣ d*T at eps
    rwa [exactQ] at eps
  · intro e
    have e' : d*(q/d)∣d*T := exactQ.symm ▸ e
    exact Nat.dvd_of_mul_dvd_mul_left dpos e'

/-- Natural walk counts without truncating the signed residue ay-x. -/
def PaidNat (a b r q T : Nat) : Prop :=
  ∃ x y k l : Nat, x<a ∧ y<b ∧ ¬ (q:Int)∣(a:Int)*y-x ∧
    T=x+a*k+r*l ∧ T=y+k+b*l

theorem naturalGate {a b r q T : Nat}
    (ha : 2≤a) (hr : r<b) (det : q+r=a*b) (qp : 0<q) (sat : a*b≤T) :
    PaidNat a b r q T ↔ ¬effective q a∣T := by
  have detI : (q:Int)=(a:Int)*b-r := by
    have he : ((q+r:Nat):Int)=((a*b:Nat):Int) := congrArg (fun z : Nat => (z:Int)) det
    rw [Int.ofNat_add,Int.ofNat_mul] at he
    omega
  have satI : (a:Int)*b≤T := by
    rw [← Int.ofNat_mul]
    omega
  have iff := saturationGate (a:=(a:Int)) (b:=(b:Int)) (r:=(r:Int)) (q:=(q:Int)) (T:=(T:Int))
    (by omega) (by omega) (by omega) detI (by omega) satI
  have link : ((q:Int) ∣ ((a:Int)-1)*T) ↔ effective q a∣T := by
    have shift : ((a-1:Nat):Int)=(a:Int)-1 := Int.ofNat_sub (by omega)
    rw [← shift,← Int.ofNat_mul,Int.ofNat_dvd,effective_iff qp]
  rw [← link,← iff]
  constructor
  · rintro ⟨x,y,k,l,hx,hy,allowed,er,eb⟩
    have er' := congrArg Int.ofNat er
    have eb' := congrArg Int.ofNat eb
    simp only [Int.ofNat_add,Int.ofNat_mul] at er' eb'
    exact ⟨x,y,k,l,by omega,by omega,by omega,by omega,allowed,by omega,by omega,by omega,by omega⟩
  · rintro ⟨x,y,k,l,loX,hiX,loY,hiY,allowed,loK,loL,er,eb⟩
    have xc := Int.toNat_of_nonneg loX
    have yc := Int.toNat_of_nonneg loY
    have kc := Int.toNat_of_nonneg loK
    have lc := Int.toNat_of_nonneg loL
    refine ⟨x.toNat,y.toNat,k.toNat,l.toNat,by omega,by omega,?_ ,?_ ,?_⟩
    · rwa [xc,yc]
    · apply Int.ofNat_inj.mp
      simp only [Int.ofNat_add,Int.ofNat_mul,xc,kc,lc]
      omega
    · apply Int.ofNat_inj.mp
      simp only [Int.ofNat_add,Int.ofNat_mul,yc,kc,lc]
      omega

end ILR.G2Gate

#print axioms ILR.G2Gate.slotCover
#print axioms ILR.G2Gate.saturationGate

#print axioms ILR.G2Gate.effective_iff
#print axioms ILR.G2Gate.naturalGate
