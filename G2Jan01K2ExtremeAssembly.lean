import G2Jan01K2ExtremeBatch

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

def parallelFilter {G : Graph n} (a : Fiber.G) (C : Circle G) : Bool := decide (detN a (circleVector C.trace)=0)

theorem actual_extreme_from_short_skeleton (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true)
    (D : Decomposition G u w p) (anchor : Circle G) (ha : anchor∈D.circles)
    (oneSide : ∀ v c, SimpleCycle G v c → 0≤detN (circleVector anchor.trace) (circleVector c))
    (nonparallelBudget : let l := D.circles.filter (fun t=> !parallelFilter (circleVector anchor.trace) t)
      rSum l+bSum l≤58*n*n*n)
    (oldIso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (T : Nat) (Tn : n<T)
    (outside : ∀ i j : Nat, T≤i+j →
      detN (circleVector anchor.trace) (i,j)=detN (circleVector anchor.trace) (totalRed color p,totalBlue color p) →
      OutsideAt G anchor.trace i j)
    (oldLong : max (T+n*n) (6*n+59*n*n*n+n*n)<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤max (T+n*n) (6*n+59*n*n*n+n*n) ∧ IsPoint (inputSet G U i j) w := by
  obtain ⟨S⟩ := short_skeleton D pack anchor ha
  let a := circleVector anchor.trace
  let par := S.rest.filter (parallelFilter a)
  let off := S.rest.filter (fun t=> !parallelFilter a t)
  let base : Fiber.G := (totalRed color S.skeleton,totalBlue color S.skeleton)
  let old : Fiber.G := (totalRed color p,totalBlue color p)
  let m := minus (inc old) (inc base)
  let P := fun (_ : Fin n) (c : List (Step n)) => ∃ z, z∈vertices c ∧ z∈u::vertices S.skeleton
  let Ds := selectedVectors G P
  have ap : 0<a.1+a.2 := by
    have q := anchor.simple.1
    simp only [a,circleVector,counts_length]
    omega
  have an : a.1+a.2≤n := cycleVector_le anchor.simple
  have abase : a∈Ds := by
    have anchorNonempty : anchor.trace≠[] := by have q:=anchor.simple.1; intro e; simp [e] at q
    have v : ∃ z, z∈vertices anchor.trace := by
      cases eq : anchor.trace with
      | nil => contradiction
      | cons c cs => exact ⟨c.2,by simp [vertices,eq]⟩
    obtain ⟨z,hz⟩ := v
    exact (selectedVectors_iff G _ _).mpr ⟨anchor.root,anchor.trace,anchor.simple,⟨z,hz,S.anchorVisited z hz⟩,rfl⟩
  have baseN : base.1+base.2≤6*n := by
    have ll := S.short
    have count := total_counts_length color S.skeleton
    simp only [base]
    omega
  have parProp : ∀ t∈par, detN a (circleVector t.trace)=0 := by
    intro t ht
    have hh := List.mem_filter.mp ht
    exact of_decide_eq_true hh.2
  obtain ⟨e,e0,en,guard⟩ := actual_extreme_batch_selector G anchor.root anchor.trace anchor.simple oneSide
  obtain ⟨keep,del,k,short,perm,dr,db⟩ := actual_parallel_instance_compress a e ap e0 par parProp
  have offCost : rSum off+bSum off≤58*n*n*n := by
    have fp := S.originalInstances.filter (fun t=> !parallelFilter a t)
    rw [List.filter_append] at fp
    have rr := rSum_perm fp
    have bb := bSum_perm fp
    rw [rSum_append] at rr
    rw [bSum_append] at bb
    change rSum (D.circles.filter (fun t=> !parallelFilter a t))=rSum (S.kept.filter (fun t=> !parallelFilter a t))+rSum off at rr
    change bSum (D.circles.filter (fun t=> !parallelFilter a t))=bSum (S.kept.filter (fun t=> !parallelFilter a t))+bSum off at bb
    change rSum (D.circles.filter (fun t=> !parallelFilter a t))+bSum (D.circles.filter (fun t=> !parallelFilter a t))≤58*n*n*n at nonparallelBudget
    omega
  have keepCost : rSum keep+bSum keep≤n*n*n := by
    have px := Nat.le_trans (pivot_le a) an
    have mp := Nat.mul_le_mul en px
    have l : keep.length≤n*n := by omega
    have z := Nat.mul_le_mul_left n l
    have q := family_cost keep
    rw [←Nat.mul_assoc] at z
    omega
  let cs := keep++off
  let r := cs.map (fun C=>circleVector C.trace)
  let R := 59*n*n*n
  have rMem : ∀ v∈r, v∈Ds := by
    intro v hv
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hv
    have mem : C∈S.rest := by
      rcases List.mem_append.mp hC with hk | ho
      · exact (List.mem_filter.mp (perm.mem_iff.mp (List.mem_append.mpr (Or.inl hk)))).1
      · exact (List.mem_filter.mp ho).1
    exact (selectedVectors_iff G _ _).mpr ⟨C.root,C.trace,C.simple,S.allRemaindersMeet C mem,rfl⟩
  have rFee : fee r≤R := by
    have e := congrArg len (circleInstance_mass cs)
    change len (mass r)=len (inc (rSum cs,bSum cs)) at e
    rw [len_mass] at e
    simp only [len,inc,cs,rSum_append,bSum_append] at e
    have eqN : 59*n*n*n=58*n*n*n+n*n*n := by rw [show (59:Nat)=58+1 by decide,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    rw [show R=59*n*n*n from rfl,eqN]
    omega
  have filterPerm : (par++off).Perm S.rest := List.filter_append_perm (parallelFilter a) S.rest
  have fR := rSum_perm filterPerm
  have fB := bSum_perm filterPerm
  rw [rSum_append] at fR
  rw [bSum_append] at fB
  have kR := rSum_perm perm
  have kB := bSum_perm perm
  rw [rSum_append] at kR
  rw [bSum_append] at kB
  have totalR : old.1=base.1+rSum cs+k*e*a.1 := by
    have h := S.exactR
    simp only [base,old,totalRed,cs,rSum_append]
    omega
  have totalB : old.2=base.2+bSum cs+k*e*a.2 := by
    have h := S.exactB
    simp only [base,old,totalBlue,cs,bSum_append]
    omega
  have along : Along (inc a) (minus m (mass r)) := by
    refine ⟨(k*e:Nat),?_⟩
    have eq : mass r=inc (rSum cs,bSum cs) := circleInstance_mass cs
    rw [eq]
    apply Prod.ext
    · simp only [m,minus,inc,scale,Int.ofNat_mul]
      have h := congrArg (fun z : Nat => (z:Int)) totalR
      simp only [Int.ofNat_add,Int.ofNat_mul] at h
      omega
    · simp only [m,minus,inc,scale,Int.ofNat_mul]
      have h := congrArg (fun z : Nat => (z:Int)) totalB
      simp only [Int.ofNat_add,Int.ofNat_mul] at h
      omega
  have aLen : 0<len (inc a) := cycleVector_pos anchor.simple
  have oldEq : plus (inc base) m=inc old := by apply Prod.ext <;> simp [m,minus,plus] <;> omega
  have bound : max (T+e*n) (base.1+base.2+R+e*n)≤max (T+n*n) (6*n+R+n*n) := by
    have en' := Nat.mul_le_mul_right n en
    have h1 : T+e*n≤T+n*n := by omega
    have h2 : base.1+base.2+R+e*n≤6*n+R+n*n := by omega
    omega
  have long : (max (T+e*n) (base.1+base.2+R+e*n):Nat)<len (plus (inc base) m) := by
    rw [oldEq]
    simp only [len,inc]
    change max (T+n*n) (6*n+R+n*n)<old.1+old.2 at oldLong
    omega
  obtain ⟨xs,l,xmem,lo,hi,eq,same⟩ := near_length_lift Ds a n e T R
    (selectedVectors_budget G _) abase aLen e0 base r rMem rFee along long
  let i := base.1+(parikhSum xs).1
  let j := base.2+(parikhSum xs).2
  have newLen : T≤i+j := by simp only [i,j,fee] at lo ⊢; omega
  have large : n<i+j := by omega
  have newEq : inc (i,j)=plus (inc base) (mass xs) := by
    apply Prod.ext <;> simp [i,j,inc,plus,mass,Int.ofNat_add]
  have heightEq : detN a (i,j)=detN a old := by
    change height (inc a) (inc (i,j))=height (inc a) (inc old)
    rw [newEq,height_add,same,←height_add,oldEq]
  have oa : OutsideAt G anchor.trace i j := outside i j newLen heightEq
  have ga := guard i j l large oa
  have gb : DropGuard G i j (anchor.root,anchor.trace,0) := Or.inl ⟨[],by simp,by simp [paidRed],by simp [paidBlue]⟩
  have rel : m=plus (mass xs) (plus (scale ((l*e:Nat):Int) (inc a)) (scale (0:Int) (inc a))) := by
    rw [eq]
    apply Prod.ext <;> simp [plus,scale]
  have actualIso := two_trim_actual_isolation G U pack u w S.skeleton color hit S.actual P
    (fun _ _ _ h=>h) xs xmem (anchor.root,anchor.trace,l*e) (anchor.root,anchor.trace,0)
    anchor.simple anchor.simple old oldIso (by simp only [i,j,base,fee] at large ⊢; omega) rel ga gb
  refine ⟨i,j,?_,actualIso⟩
  have fin := Nat.le_trans hi bound
  simp only [i,j,fee] at fin ⊢
  change base.1+(parikhSum xs).1+(base.2+(parikhSum xs).2)≤max (T+n*n) (6*n+R+n*n)
  omega

end ILR.G2Jan01
#print axioms ILR.G2Jan01.actual_extreme_from_short_skeleton
