import G2Jan01K2SectorDispatch

namespace ILR.G2Jan01

open Fiber

def cubicCap (n : Nat) : Nat := 200*(n*n*n)
def sectorH (n : Nat) : Nat := 10*(n*n)
def extremeT (n : Nat) : Nat := 100*(n*n*n)

theorem cubic_numbers (n : Nat) (np : 0<n) :
    7*n*n<sectorH n ∧ n<extremeT n ∧ 58*n*n*n<extremeT n ∧
      max (extremeT n+n*n) (6*n+59*n*n*n+n*n)≤cubicCap n ∧
      6*n+(2*sectorH n+2*n*n)*n≤cubicCap n ∧
      6*n+max ((sectorH n+n*n+10*(n*n))*n) ((10+6)*n*n*n+n*n*n)≤cubicCap n := by
  have nn : n≤n*n := by have t := Nat.mul_le_mul_left n np; simpa using t
  have n3 : n*n≤n*n*n := by have t := Nat.mul_le_mul_left (n*n) np; simpa using t
  have n2p : 1≤n*n := Nat.mul_pos np np
  have n3p : 1≤n*n*n := Nat.mul_pos n2p np
  simp only [sectorH,extremeT,cubicCap]
  have e7 : 7*n*n=7*(n*n) := by rw [Nat.mul_assoc]
  have e58 : 58*n*n*n=58*(n*n*n) := by rw [Nat.mul_assoc 58 n n,Nat.mul_assoc 58 (n*n) n]
  have e59 : 59*n*n*n=59*(n*n*n) := by rw [Nat.mul_assoc 59 n n,Nat.mul_assoc 59 (n*n) n]
  have e16 : (10+6)*n*n*n=16*(n*n*n) := by rw [Nat.mul_assoc (10+6) n n,Nat.mul_assoc (10+6) (n*n) n]
  have e22 : (2*(10*(n*n))+2*n*n)*n=22*(n*n*n) := by
    have m : 2*(10*(n*n))+2*n*n=22*(n*n) := by rw [←Nat.mul_assoc 2 10 (n*n),Nat.mul_assoc 2 n n]; omega
    rw [m,Nat.mul_assoc]
  have e21 : (10*(n*n)+n*n+10*(n*n))*n=21*(n*n*n) := by
    have m : 10*(n*n)+n*n+10*(n*n)=21*(n*n) := by omega
    rw [m,Nat.mul_assoc]
  rw [e7,e58,e59,e16,e22,e21]
  omega

/-- From the signed shifted point's small left height to the exact old
extreme case. The true pre-reference offset is bounded by 6n and remains
explicit in the proof. -/
theorem finish_left_extreme (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w v : Fin n) (p ref : List (Step n)) (color refColor : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (oldIso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (sizeRef : ref.length+1≤6*n)
    (a d : Fiber.G) (apos : 0<len (inc a)) (dpos : 0<len (inc d))
    (an : a.1+a.2≤n) (dn : d.1+d.2≤n) (pos : 0<detN a d)
    (oneSide : ∀ v c, SimpleCycle G v c → 0≤detN a (circleVector c))
    (neighbor : ∀ v c, SimpleCycle G v c → detN a (circleVector c)≠0 → 0≤detN d (circleVector c))
    (small : height (inc a)
      (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed refColor ref,totalBlue refColor ref)))
         ≤(sectorH n:Int)*detN a d)
    (long : cubicCap n<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let base : Fiber.G := (totalRed refColor ref,totalBlue refColor ref)
  let old : Fiber.G := (totalRed color p,totalBlue color p)
  have np : 0<n := by have h := v.isLt; omega
  obtain ⟨_,tn,tb,extCap,_,_⟩ := cubic_numbers n np
  have bCount := total_counts_length refColor ref
  have bFee : base.1+base.2≤6*n := by simp only [base]; omega
  have aLen : len (inc a)≤(n:Int) := by simp [len,inc]; omega
  have bLen : len (inc base)≤6*(n:Int) := by simp [len,inc]; omega
  have b0 : 0≤len (inc base) := by simp [len,inc]; omega
  have bound := Int.mul_le_mul aLen bLen b0 (show 0≤(n:Int) by omega)
  have e : (n:Int)*(6*(n:Int))=6*((n:Int)*n) := by simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  rw [e] at bound
  have bh := (natHeight_bound a base).2
  change detN a base≤len (inc a)*len (inc base) at bh
  change height (inc a) (minus (inc old) (inc base))≤(sectorH n:Int)*detN a d at small
  rw [height_sub] at small
  change detN a old-detN a base≤(sectorH n:Int)*detN a d at small
  have hScale : ((sectorH n:Nat):Int)=10*((n:Int)*n) := by simp [sectorH,Int.ofNat_mul]
  rw [hScale] at small
  have extra := Int.mul_le_mul_of_nonneg_right (show 1≤detN a d by omega)
    (Int.mul_nonneg (show 0≤(n:Int) by omega) (show 0≤(n:Int) by omega))
  rw [Int.one_mul,Int.mul_comm (detN a d)] at extra
  have oldH : detN a old≤57*((n:Int)*n)*detN a d := by
    have e16 : 57*((n:Int)*n)*detN a d=10*((n:Int)*n)*detN a d+47*((n:Int)*n)*detN a d := by
      rw [show (57:Int)=10+47 by decide,Int.add_mul,Int.add_mul]
    rw [e16]
    have extra47 := Int.mul_le_mul_of_nonneg_left extra (show 0≤(47:Int) by omega)
    have extra47' : 47*((n:Int)*n)≤47*((n:Int)*n)*detN a d := by
      rw [Int.mul_assoc 47 ((n:Int)*n) (detN a d)]
      exact extra47
    have extra6 : 6*((n:Int)*n)≤47*((n:Int)*n) := by
      have q := Int.mul_nonneg (show 0≤(n:Int) by omega) (show 0≤(n:Int) by omega)
      omega
    omega
  obtain ⟨i,j,bound,iso⟩ := cubic_left_extreme G U pack u w p color hit tr a d apos dpos an dn pos oneSide neighbor
    oldH oldIso (extremeT n) tn tb (Nat.lt_of_le_of_lt extCap long)
  exact ⟨i,j,Nat.le_trans bound extCap,iso⟩

end ILR.G2Jan01
#print axioms ILR.G2Jan01.cubic_numbers
#print axioms ILR.G2Jan01.finish_left_extreme
