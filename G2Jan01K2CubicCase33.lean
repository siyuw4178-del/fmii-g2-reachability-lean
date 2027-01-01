import G2Jan01K2NearLift

namespace ILR.G2Jan01

open Fiber

/-- W2b §3.3, actual original-graph near internal direction branch.
Preserving the old exact height and growing a genuine target to the
explicit length window excludes every actual exterior opponent. -/
theorem cubic_internal_near (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (ref : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c →
       ∃ z, z∈vertices c ∧ z∈u::vertices ref)
    (ua ub uc : Fin n) (qa qb qc : List (Step n))
    (ca : SimpleCycle G ua qa) (cb : SimpleCycle G ub qb) (cc : SimpleCycle G uc qc)
    (pos : 0<detN (circleVector qa) (circleVector qb))
    (neg : detN (circleVector qa) (circleVector qc)<0)
    (old : Fiber.G) (iso : IsPoint (inputSet G U old.1 old.2) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc old) (inc (totalRed color ref,totalBlue color ref))))
    (K A T : Nat) (largeT : (K+1)*n*n*n<T)
    (small0 : 0≤height (inc (circleVector qa)) (minus (inc old) (inc (totalRed color ref,totalBlue color ref))))
    (small : height (inc (circleVector qa)) (minus (inc old) (inc (totalRed color ref,totalBlue color ref)))
        ≤((A:Int)*((n:Int)*n))*detN (circleVector qa) (circleVector qb))
    (nearTop : detN (circleVector qa) old≤(K:Int)*n*len (inc (circleVector qa)))
    (nearBot : -((K:Int)*n*len (inc (circleVector qa)))≤detN (circleVector qa) old)
    (long : max (T+n*n*n) (6*n+(A+6)*n*n*n+n*n*n)<old.1+old.2) :
    ∃ i j : Nat, i+j≤max (T+n*n*n) (6*n+(A+6)*n*n*n+n*n*n) ∧
      IsPoint (inputSet G U i j) w := by
  let a := circleVector qa
  let b := circleVector qb
  let c := circleVector qc
  let base : Fiber.G := (totalRed color ref,totalBlue color ref)
  let Ds := selectedVectors G (fun _ _=>True)
  let m := minus (inc old) (inc base)
  let R := (A+6)*n*n*n
  have aD : a∈Ds := (selectedVectors_iff G _ _).mpr ⟨ua,qa,ca,True.intro,rfl⟩
  have bD : b∈Ds := (selectedVectors_iff G _ _).mpr ⟨ub,qb,cb,True.intro,rfl⟩
  have cD : c∈Ds := (selectedVectors_iff G _ _).mpr ⟨uc,qc,cc,True.intro,rfl⟩
  have np : 1≤n := by have ll := ca.length_le; have pp := ca.1; omega
  have ns : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
  have ns3 : n*n≤n*n*n := by have t := Nat.mul_le_mul_left (n*n) np; simpa using t
  have nn : n*n*n≤(K+1)*n*n*n := by
    have z := Nat.mul_le_mul_right (n*n*n) (show 1≤K+1 by omega)
    simpa [Nat.mul_assoc] using z
  have baseN : base.1+base.2≤6*n := by
    have count := total_counts_length color ref
    simp only [base]; omega
  obtain ⟨e,e0,eN,guard⟩ := actual_batch_selector G ua qa ca
  obtain ⟨r,mem,rf,along⟩ := two_sided_signed_fiber Ds a b c n A
    (selectedVectors_budget G _) aD bD cD pos neg lat small0 small
  have ap : 0<len (inc a) := cycleVector_pos ca
  have aN : len (inc a)≤(n:Int) := by
    have h := cycleVector_le ca
    simp only [a,len,inc]; omega
  have pfee : max (T+e*n) (base.1+base.2+R+e*n)≤max (T+n*n*n) (6*n+R+n*n*n) := by
    have e1 := Nat.mul_le_mul_right n eN
    have x : T+e*n≤T+n*n*n := by omega
    have y : base.1+base.2+R+e*n≤6*n+R+n*n*n := by omega
    omega
  have eqOld : plus (inc base) m=inc old := by
    apply Prod.ext <;> simp [m,minus,plus] <;> omega
  have long' : (max (T+e*n) (base.1+base.2+R+e*n):Nat)<len (plus (inc base) m) := by
    rw [eqOld]
    simp only [len,inc]
    change max (T+n*n*n) (6*n+R+n*n*n)<old.1+old.2 at long
    omega
  obtain ⟨xs,k,xmem,lo,hi,eq,same⟩ := near_length_lift Ds a n e T R
    (selectedVectors_budget G _) aD ap e0 base r mem rf along long'
  let i := base.1+(parikhSum xs).1
  let j := base.2+(parikhSum xs).2
  let new : Fiber.G := (i,j)
  have large : n<i+j := by
    simp only [i,j,fee] at lo ⊢
    omega
  have newEq : inc new=plus (inc base) (mass xs) := by
    apply Prod.ext <;> simp [new,i,j,inc,plus,mass,Int.ofNat_add]
  have newSame : detN a new=detN a old := by
    change height (inc a) (inc new)=height (inc a) (inc old)
    rw [newEq,height_add,same]
    change height (inc a) (inc base)+height (inc a) m=height (inc a) (inc old)
    rw [←height_add,eqOld]
  have oa : OutsideAt G qa i j := by
    intro v p sgn hp _ unit strict _
    have vp : 0<len (inc (circleVector p)) := cycleVector_pos hp
    have vN : len (inc (circleVector p))≤(n:Int) := by
      have b := cycleVector_le hp
      simp only [len,inc]
      omega
    have nHigh : ((K:Int)+1)*n*n*n<len (inc new) := by
      have h : ((K:Int)+1)*n*n*n<(T:Int) := by exact_mod_cast largeT
      simp only [new,i,j,len,inc,fee] at lo ⊢
      omega
    have nTop : height (inc a) (inc new)≤(K:Int)*n*len (inc a) := by
      change detN a new≤_
      rw [newSame]
      exact nearTop
    have nBot : -((K:Int)*n*len (inc a))≤height (inc a) (inc new) := by
      change _≤detN a new
      rw [newSame]
      exact nearBot
    have bad : 1≤sgn*height (inc (circleVector p)) (inc a) := by
      change 0<sgn*height (inc (circleVector p)) (inc a) at strict
      omega
    exact near_exterior_guard (inc a) (inc (circleVector p)) (inc new) n K sgn
      unit ap aN vp vN bad nTop nBot nHigh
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
  have f := Nat.le_trans hi pfee
  simp only [i,j,fee] at f ⊢
  change base.1+(parikhSum xs).1+(base.2+(parikhSum xs).2)≤max (T+n*n*n) (6*n+R+n*n*n)
  omega

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_internal_near
