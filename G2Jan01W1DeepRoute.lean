import G2Jan01W1AnchoredReference

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

def inputVec (c : Bool) (p : List (Step n)) : V :=
    inc (totalRed c p,totalBlue c p)

theorem inputVec_diff (c : Bool) (p q : List (Step n)) :
    minus (inputVec c p) (inputVec c q)=minus (inc (circleVector p)) (inc (circleVector q)) := by
  cases c <;> ext <;> simp [inputVec,totalRed,totalBlue,inc,circleVector,minus,Int.ofNat_add]

theorem inputVec_add {p q w : List (Step n)} (c : Bool)
    (e : inc (circleVector w)=plus (inc (circleVector p)) (inc (circleVector q))) :
    inputVec c w=plus (inputVec c p) (inc (circleVector q)) := by
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  cases c <;> ext <;> simp [inputVec,totalRed,totalBlue,inc,circleVector,plus,Int.ofNat_add] at * <;> omega

theorem vector_bank_budget (G : Graph n) (roots : List (Fin n)) :
    GenBudget (2*n) (vectorsAtRoots G roots) := by
  intro v hv
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hv
  have q := (loopWords_spec G roots W).mp hW
  simpa [circleVector,counts_length] using q.2.2.2

/-- True graph realization of the nonnegative generator list, with every
generator being an actual short closed walk at an actual retained root. -/
theorem pump_root_vectors {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y)
    (roots : List (Fin n)) (seen : ∀ r∈roots,r∈x::vertices p)
    (L : List Fiber.G) (mem : ∀ v∈L,v∈vectorsAtRoots G roots) :
    ∃ q,Trace G x q y ∧ inc (circleVector q)=plus (inc (circleVector p)) (mass L) ∧
      q.length=p.length+fee L ∧ ∀ z∈x::vertices p,z∈x::vertices q := by
  induction L generalizing p with
  | nil =>
    refine ⟨p,tr,?_,?_,fun z h=>h⟩
    · ext <;> simp [plus,mass,inc,parikhSum]
    · simp [fee,parikhSum]
  | cons v L ih =>
    obtain ⟨W,hW,e⟩ := List.mem_map.mp (mem v (by simp))
    have hW' := (loopWords_spec G roots W).mp hW
    obtain ⟨q,hq,lq,eq,keep,_⟩ := insert_vector_loop tr hW'.2.1 (seen W.1 hW'.1)
    obtain ⟨r,hr,er,lr,kr⟩ := ih hq (fun z hz=>keep z (seen z hz))
      (fun z hz=>mem z (List.mem_cons_of_mem _ hz))
    refine ⟨r,hr,?_,?_,fun z hz=>kr z (keep z hz)⟩
    · rw [er,eq,e]
      have ee : mass (v::L)=plus (inc v) (mass L) := by ext <;> simp [mass,parikhSum,inc,plus,Int.ofNat_add]
      rw [ee]
      ext <;> simp [plus,Int.add_assoc]
    · have ve : v.1+v.2=W.2.length := by rw [←e]; exact counts_length _
      simp only [fee,parikhSum] at lr ⊢
      omega

theorem det_cap (a b : Fiber.G) (ha : dirLen a≤n) (hb : dirLen b≤n)
    (pos : 0<detN a b) : (detN a b).natAbs≤n*n := by
  have m := Nat.mul_le_mul (show a.1≤n by unfold dirLen at ha; omega)
    (show b.2≤n by unfold dirLen at hb; omega)
  have c := Int.ofNat_le.mpr m
  have h := Int.natAbs_of_nonneg (le_of_lt pos)
  have sub0 : 0≤(a.2:Int)*(b.1:Int) := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.ofNat_mul] at c
  have bound : (detN a b).natAbs≤n*n := by
    apply Int.ofNat_le.mp
    rw [h,Int.ofNat_mul]
    simp only [detN,height,inc]
    omega
  exact bound

theorem bank_residue_transfer (a b : Fiber.G) (pos : 0<detN a b)
    (Ds : List Fiber.G) {w : V} (h : Span Ds w) :
    ∃ ret : List Fiber.G, ret.length<(detN a b).natAbs ∧
      (∀ v∈ret,v∈Ds) ∧ InLattice (inc a) (inc b) (minus w (mass ret)) := by
  obtain ⟨ys,mem,mod⟩ := span_nonnegative_mod Ds a b pos h
  obtain ⟨ret,del,lt,rs,ds,e,lat⟩ := compress_residue a b pos ys
  have h := lattice_add mod lat
  have e' : plus (minus w (mass ys)) (mass del)=minus w (mass ret) := by
    rw [e]
    ext <;> simp [plus,minus] <;> omega
  rw [e'] at h
  exact ⟨ret,lt,fun v hv=>mem v (rs v hv),h⟩

def deepThreshold (n : Nat) : Nat := 6*n*n*n*n+1

/-- Exact true deep-route transfer from an original hit, on the genuine
signed route lattice. The finite residue uses |det|, not |det|². Every
short-root generator is inserted in its original SCC. Both anchor
cycles are pumped with nonnegative integer multiplicity. -/
theorem actual_deep_route_transfer {x y : Fin n} {old : List (Step n)} (tr : Trace G x old y)
    (c : Bool) (A B : Circle (routeGraph G x old)) (target : Fiber.G)
    (pos : 0<detN (circleVector A.trace) (circleVector B.trace))
    (lat : minus (inc target) (inputVec c old)∈Gamma (routeGraph G x old) Finset.univ)
    (left : (deepThreshold n:Int)≤detN (circleVector A.trace) target)
    (right : (deepThreshold n:Int)≤detN target (circleVector B.trace)) :
    RouteHit (routeGraph G x old) c x y target.1 target.2 := by
  let R := routeGraph G x old
  let a := circleVector A.trace
  let b := circleVector B.trace
  obtain ⟨ref⟩ := actual_anchored_reference tr A B
  let roots := x::vertices ref.base
  let Ds := vectorsAtRoots R roots
  have cover : ∀ z p,SimpleCycle R z p→∃ r∈roots,SameSCC R r z :=
    fun z p h=>ref.cover ⟨z,p,h⟩
  have all := bank_covers_gamma R roots cover
  have oldRef : minus (inputVec c old) (inputVec c ref.base)∈Gamma R Finset.univ := by
    rw [inputVec_diff]
    exact ref.signed
  have sum := (Gamma R Finset.univ).add_mem lat oldRef
  have e : plus (minus (inc target) (inputVec c old)) (minus (inputVec c old) (inputVec c ref.base)) =
      minus (inc target) (inputVec c ref.base) := by ext <;> simp [plus,minus]
  change plus (minus (inc target) (inputVec c old)) (minus (inputVec c old) (inputVec c ref.base))∈Gamma R Finset.univ at sum
  rw [e] at sum
  have span : Span Ds (minus (inc target) (inputVec c ref.base)) := all sum
  obtain ⟨ret,lret,mem,rem⟩ := bank_residue_transfer a b pos Ds span
  have ha : dirLen a≤n := cycleVector_le A.simple
  have hb : dirLen b≤n := cycleVector_le B.simple
  have cap := det_cap a b ha hb pos
  have feeBound := fee_le_length (2*n) ret (fun v hv=>vector_bank_budget R roots v (mem v hv))
  have np : 0<n := Fin.pos x
  have dBound : ret.length+1≤n*n := by omega
  have cost1 := Nat.mul_le_mul_right (2*n) dBound
  rw [Nat.add_mul,Nat.one_mul] at cost1
  have n3 : n≤n*n*n := by
    have h := Nat.mul_le_mul_left n np
    have a : n≤n*n := by simpa using h
    exact a.trans (by have := Nat.mul_le_mul_left (n*n) np; simpa using this)
  obtain ⟨ref2,tr2,vr,l2,keep⟩ := pump_root_vectors ref.actual roots (fun _ h=>h) ret mem
  have i2 : inputVec c ref2=plus (inputVec c ref.base) (mass ret) := by
    have h1 := congrArg Prod.fst vr
    have h2 := congrArg Prod.snd vr
    cases c <;> ext <;> simp [inputVec,totalRed,totalBlue,inc,circleVector,plus,Int.ofNat_add] at * <;> omega
  have rlat : InLattice (inc a) (inc b) (minus (inc target) (inputVec c ref2)) := by
    have e : minus (minus (inc target) (inputVec c ref.base)) (mass ret)=minus (inc target) (inputVec c ref2) := by
      rw [i2]; ext <;> simp [plus,minus] <;> omega
    rwa [e] at rem
  have refLen := ref.short
  have short2 : ref2.length+1≤5*n*n*n := by
    have e : n*n*(2*n)=2*(n*n*n) := by ring
    rw [e] at cost1
    have eq : 5*n*n*n=5*(n*n*n) := by ring
    rw [eq]
    omega
  let z := (totalRed c ref2,totalBlue c ref2)
  have zz : dirLen z≤5*n*n*n := by
    have h := total_counts_length c ref2
    unfold dirLen z
    omega
  have bigA := (natHeight_bound a z).2
  have bigB := (natHeight_bound b z).1
  have hza : len (inc a)≤(n:Int) := by simpa [len,inc,dirLen] using (Int.ofNat_le.mpr ha)
  have hzb : len (inc b)≤(n:Int) := by simpa [len,inc,dirLen] using (Int.ofNat_le.mpr hb)
  have hz : len (inc z)≤5*(n:Int)*n*n := by simpa [len,inc,dirLen,Int.ofNat_mul] using (Int.ofNat_le.mpr zz)
  have z0 : 0≤len (inc z) := by simp [len,inc]; omega
  have n0 : (0:Int)≤n := by omega
  have bA := Int.mul_le_mul hza hz z0 n0
  have bB := Int.mul_le_mul hzb hz z0 n0
  have boundA : height (inc a) (inc z)≤5*(n:Int)*n*n*n := by
    have e : (n:Int)*(5*(n:Int)*n*n)=5*(n:Int)*n*n*n := by ring
    rw [e] at bA
    omega
  have boundB : - (5*(n:Int)*n*n*n)≤height (inc b) (inc z) := by
    have e : (n:Int)*(5*(n:Int)*n*n)=5*(n:Int)*n*n*n := by ring
    rw [e] at bB
    omega
  have Tbig : 5*(n:Int)*n*n*n≤(deepThreshold n:Int) := by
    unfold deepThreshold
    simp only [Int.ofNat_add,Int.ofNat_mul]
    have p : 0≤(n:Int)*n*n*n := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg n0 n0) n0) n0
    have eq : (6:Int)*n*n*n*n=5*(n:Int)*n*n*n+(n:Int)*n*n*n := by ring
    change 5*(n:Int)*n*n*n≤6*(n:Int)*n*n*n+1
    rw [eq]
    omega
  have inA : 0≤height (inc a) (minus (inc target) (inputVec c ref2)) := by
    rw [height_sub]
    change (deepThreshold n:Int)≤height (inc a) (inc target) at left
    change height (inc a) (inc z)≤_ at boundA
    change 0≤height (inc a) (inc target)-height (inc a) (inc z)
    omega
  have inB : 0≤height (minus (inc target) (inputVec c ref2)) (inc b) := by
    have e : height (minus (inc target) (inputVec c ref2)) (inc b)=
        height (inc target) (inc b)+height (inc b) (inc z) := by
      simp [height,minus,z,inputVec,Int.sub_mul,Int.mul_sub,Int.mul_comm]
      omega
    rw [e]
    change (deepThreshold n:Int)≤height (inc target) (inc b) at right
    omega
  obtain ⟨k,l,r1,r2⟩ := rlat
  have kl := cone_lattice_coefficients_nonnegative (inc a) (inc b)
    (minus (inc target) (inputVec c ref2)) k l pos inA inB r1 r2
  have Aroot : A.root∈x::vertices ref2 := keep _ ref.hitA
  have Broot : B.root∈x::vertices ref2 := keep _ ref.hitB
  obtain ⟨p,hp,keepP,rp,bp⟩ := tr2.splice_true_cycle A.simple
    (Trace.end_in_dest A.simple.2.1 A.simple.1) Aroot k.toNat
  have Broot' : B.root∈x::vertices p := by
    rcases List.mem_cons.mp Broot with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (keepP h)
  obtain ⟨q,hq,_,rq,bq⟩ := hp.splice_true_cycle B.simple
    (Trace.end_in_dest B.simple.2.1 B.simple.1) Broot' l.toNat
  have ka := Int.toNat_of_nonneg kl.1
  have la := Int.toNat_of_nonneg kl.2
  have red : totalRed c q=target.1 := by
    simp only [minus,inputVec,inc,a,b,circleVector] at r1
    rw [←ka,←la] at r1
    have aeq := congrArg Int.ofNat rq
    have beq := congrArg Int.ofNat rp
    simp only [Int.ofNat_add,Int.ofNat_mul] at aeq beq
    cases c <;> simp [totalRed] at * <;> omega
  have blue : totalBlue c q=target.2 := by
    simp only [minus,inputVec,inc,a,b,circleVector] at r2
    rw [←ka,←la] at r2
    have aeq := congrArg Int.ofNat bq
    have beq := congrArg Int.ofNat bp
    simp only [Int.ofNat_add,Int.ofNat_mul] at aeq beq
    cases c <;> simp [totalBlue] at * <;> omega
  exact ⟨q,hq,red,blue⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_deep_route_transfer
#print axioms ILR.G2Jan01.W1.bank_residue_transfer
#print axioms ILR.G2Jan01.W1.pump_root_vectors
