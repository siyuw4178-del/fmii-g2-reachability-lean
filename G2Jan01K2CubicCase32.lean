import G2Jan01K2CubicCase31

namespace ILR.G2Jan01

open Fiber

/-- W2b §3.2, complete real graph branch when the direction to be shortened
is internal and the other Cramer coefficient is bounded. All cycles, true
reference and original input channel are unchanged; only one true period
batch is removed. -/
theorem cubic_internal_one_sector (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (ref : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c →
       ∃ z, z∈vertices c ∧ z∈u::vertices ref)
    (ua ub uc : Fin n) (qa qb qc : List (Step n))
    (ca : SimpleCycle G ua qa) (cb : SimpleCycle G ub qb) (cc : SimpleCycle G uc qc)
    (pos : 0<detN (circleVector qa) (circleVector qb))
    (neg : detN (circleVector qa) (circleVector qc)<0)
    (adj : ∀ v c, SimpleCycle G v c →
       0≤detN (circleVector c) (circleVector qa) ∨
       0≤detN (circleVector qb) (circleVector c))
    (old : Fiber.G) (iso : IsPoint (inputSet G U old.1 old.2) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc old) (inc (totalRed color ref,totalBlue color ref))))
    (H A : Nat) (largeH : 7*n*n<H)
    (small0 : 0≤height (inc (circleVector qa)) (minus (inc old) (inc (totalRed color ref,totalBlue color ref))))
    (small : height (inc (circleVector qa)) (minus (inc old) (inc (totalRed color ref,totalBlue color ref)))
        ≤((A:Int)*((n:Int)*n))*detN (circleVector qa) (circleVector qb))
    (long : (max ((H+n*n+A*(n*n))*n) ((A+6)*n*n*n+n*n*n):Nat)<
        len (minus (inc old) (inc (totalRed color ref,totalBlue color ref)))) :
    ∃ i j : Nat, i+j≤6*n+max ((H+n*n+A*(n*n))*n) ((A+6)*n*n*n+n*n*n) ∧
      IsPoint (inputSet G U i j) w := by
  let a := circleVector qa
  let b := circleVector qb
  let c := circleVector qc
  let base : Fiber.G := (totalRed color ref,totalBlue color ref)
  let Ds := selectedVectors G (fun _ _=>True)
  let m := minus (inc old) (inc base)
  let B := A*(n*n)
  let R := (A+6)*n*n*n
  have aD : a∈Ds := (selectedVectors_iff G _ _).mpr ⟨ua,qa,ca,True.intro,rfl⟩
  have bD : b∈Ds := (selectedVectors_iff G _ _).mpr ⟨ub,qb,cb,True.intro,rfl⟩
  have cD : c∈Ds := (selectedVectors_iff G _ _).mpr ⟨uc,qc,cc,True.intro,rfl⟩
  have np : 1≤n := by have ll := ca.length_le; have pp := ca.1; omega
  have ns : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
  have eq7 : 7*n*n=7*(n*n) := by rw [Nat.mul_assoc]
  have largeH' : 7*(n*n)<H := by rwa [←eq7]
  have Hn : n<H := by omega
  have baseN : base.1+base.2≤6*n := by
    have count := total_counts_length color ref
    simp only [base]; omega
  obtain ⟨e,e0,eN,guard⟩ := actual_batch_selector G ua qa ca
  obtain ⟨r,mem,rf,along⟩ := two_sided_signed_fiber Ds a b c n A
    (selectedVectors_budget G _) aD bD cD pos neg lat small0 small
  have small' : height (inc a) m≤(B:Int)*detN a b := by
    change height (inc a) m≤((A*(n*n):Nat):Int)*detN a b
    simpa only [Int.ofNat_mul] using small
  have mfee : max ((H+e+B)*n) (R+e*n)≤max ((H+n*n+B)*n) (R+n*n*n) := by
    have e1 : (H+e+B)*n≤(H+n*n+B)*n := Nat.mul_le_mul_right n (by omega)
    have e2 : R+e*n≤R+n*n*n := by have ee := Nat.mul_le_mul_right n eN; omega
    omega
  have long' : (max ((H+e+B)*n) (R+e*n):Nat)<len m := by
    have eq : (max ((H+e+B)*n) (R+e*n):Nat)≤max ((H+n*n+B)*n) (R+n*n*n) := mfee
    have cast := Int.ofNat_le.mpr eq
    change (max ((H+n*n+B)*n) (R+n*n*n):Nat)<len m at long
    omega
  obtain ⟨xs,k,xmem,feeN,eq,high,same⟩ := one_direction_lift Ds a b n H e B R
    (selectedVectors_budget G _) aD bD pos e0 r mem rf along small' long'
  let i := base.1+(parikhSum xs).1
  let j := base.2+(parikhSum xs).2
  have hi : (H:Int)*detN a b≤height (inc (parikhSum xs)) (inc b) := high
  have right0 : 0≤height (inc a) (inc (parikhSum xs)) := by
    change 0≤height (inc a) (mass xs)
    rw [same]; exact small0
  have ap : 0<len (inc a) := cycleVector_pos ca
  have bp : 0<len (inc b) := cycleVector_pos cb
  have large : n<i+j := by
    have le := cramer_large_fee a b xs H pos ap bp high right0
    simp only [i,j,fee] at le ⊢
    omega
  have oa : OutsideAt G qa i j := by
    intro v c sgn hc _ unit strict _
    exact sector_guard_offset (circleVector c) a b (parikhSum xs) base H n sgn
      pos ap bp (cycleVector_pos hc) (cycleVector_le hc) baseN largeH
      (adj v c hc) unit strict hi right0
  have ga := guard i j k large oa
  have gb : DropGuard G i j (ub,qb,0) := Or.inl ⟨[],by simp,by simp [paidRed],by simp [paidBlue]⟩
  have relation : m=plus (mass xs) (plus (scale ((k*e:Nat):Int) (inc a)) (scale (0:Int) (inc b))) := by
    change minus (inc old) (inc (totalRed color ref,totalBlue color ref))=_
    rw [eq]
    apply Prod.ext <;> simp [plus,scale]
  have realIso := two_trim_actual_isolation G U pack u w ref color hit tr (fun _ _=>True)
    (fun v c h _ => anchored v c h) xs xmem (ua,qa,k*e) (ub,qb,0) ca cb old iso
    (by simp only [i,j,base,fee] at large ⊢; omega) relation ga gb
  refine ⟨i,j,?_,realIso⟩
  have f := Nat.le_trans feeN mfee
  simp only [i,j,fee] at f ⊢
  change base.1+(parikhSum xs).1+(base.2+(parikhSum xs).2)≤6*n+max ((H+n*n+B)*n) (R+n*n*n)
  omega

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_internal_one_sector
