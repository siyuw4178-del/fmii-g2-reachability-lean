import G2Jan01K2ActualLattice

/-!
A true contiguous zero block of the positive two-ray wedge: at most |det|
given original turn-count pairs suffice to recover a nonnegative pair of
whole turns. This is the complete arithmetic deletion-block step of W1c.
The enormous original route does not have to be searched.
-/
namespace ILR.G2Jan01

def parikhSum : List (Nat×Nat) → Nat×Nat
  | [] => (0,0)
  | v::vs => (v.1+(parikhSum vs).1,v.2+(parikhSum vs).2)

theorem parikhSum_append (p q : List (Nat×Nat)) :
    parikhSum (p++q) = ((parikhSum p).1+(parikhSum q).1,
      (parikhSum p).2+(parikhSum q).2) := by
  induction p with
  | nil => simp [parikhSum]
  | cons a p ih => simp [parikhSum,ih,Nat.add_assoc]

private def vec (p : Nat×Nat) : Int×Int := ((p.1:Int),(p.2:Int))
private def d2 (a b : Int×Int) : Int := a.1*b.2-a.2*b.1

def TwoRay (aR aB bR bB : Nat) (v : Nat×Nat) : Prop :=
  0≤d2 (vec (aR,aB)) (vec v) ∧ 0≤d2 (vec v) (vec (bR,bB))

theorem sum_inside_two_rays (aR aB bR bB : Nat) (xs : List (Nat×Nat))
    (inside : ∀ x∈xs, TwoRay aR aB bR bB x) :
    TwoRay aR aB bR bB (parikhSum xs) := by
  induction xs with
  | nil => simp [TwoRay,d2,vec,parikhSum]
  | cons x xs ih =>
    have hx := inside x (by simp)
    have ht := ih (fun z hz => inside z (List.mem_cons_of_mem x hz))
    constructor
    · have sA := hx.1
      have tA := ht.1
      simp only [d2,vec] at sA tA
      simp only [d2,vec,parikhSum,Int.ofNat_add,Int.mul_add,Int.add_mul]
      omega
    · have sB := hx.2
      have tB := ht.2
      simp only [d2,vec] at sB tB
      simp only [d2,vec,parikhSum,Int.ofNat_add,Int.mul_add,Int.add_mul]
      omega

theorem determinant_budget (aR aB bR bB n : Nat)
    (hi : 0<parikhDet aR aB bR bB) (aN : aR+aB≤n) (bN : bR+bB≤n) :
    (parikhDet aR aB bR bB).natAbs ≤ n*n := by
  have pos := Int.natAbs_of_nonneg (show 0≤parikhDet aR aB bR bB by omega)
  have ll := Nat.mul_le_mul (show aR≤n by omega) (show bB≤n by omega)
  have cast := Int.ofNat_le.mpr ll
  rw [Int.ofNat_mul,Int.ofNat_mul] at cast
  have ne : 0≤(aB:Int)*bR := Int.mul_nonneg (by omega) (by omega)
  unfold parikhDet at pos
  have final : ((Int.natAbs ((aR:Int)*bB-(aB:Int)*bR):Nat):Int) ≤ (n:Int)*n := by omega
  apply Int.ofNat_le.mp
  simpa only [parikhDet,Int.ofNat_mul] using final

theorem two_ray_original_block (aR aB bR bB : Nat) (xs : List (Nat×Nat))
    (detPos : 0<parikhDet aR aB bR bB)
    (enough : (parikhDet aR aB bR bB).natAbs ≤ xs.length)
    (inside : ∀ x∈xs, TwoRay aR aB bR bB x) :
    ∃ i j k l : Nat, i<j ∧ j≤(parikhDet aR aB bR bB).natAbs ∧
       0<((xs.take j).drop i).length ∧
       ((xs.take j).drop i).length≤(parikhDet aR aB bR bB).natAbs ∧
       (parikhSum ((xs.take j).drop i)).1=k*aR+l*bR ∧
       (parikhSum ((xs.take j).drop i)).2=k*aB+l*bB := by
  obtain ⟨code,faithful⟩ := two_actual_turns_lattice_code aR aB bR bB detPos
  let pref (i : Nat) : Int×Int := vec (parikhSum (xs.take i))
  let inLatticeDiff (v z : Int×Int) : Prop :=
    ∃ k l : Int, z.1-v.1=k*(aR:Int)+l*(bR:Int) ∧ z.2-v.2=k*(aB:Int)+l*(bB:Int)
  obtain ⟨i,j,ij,jd,⟨s,t,er,eb⟩⟩ :=
    finite_quotient_prefix_repeat pref code inLatticeDiff (fun _ _ h => faithful _ _ h.symm)
  let block := (xs.take j).drop i
  have seq : xs.take i ++ block = xs.take j := by
    have tt := List.take_append_drop i (xs.take j)
    rwa [List.take_take,Nat.min_eq_left (show i≤j by omega)] at tt
  have wts : parikhSum (xs.take j) =
      ((parikhSum (xs.take i)).1+(parikhSum block).1,
       (parikhSum (xs.take i)).2+(parikhSum block).2) := by
    rw [←seq,parikhSum_append]
  have wR := congrArg Prod.fst wts
  have wB := congrArg Prod.snd wts
  have sr : ((parikhSum block).1:Int)=s*(aR:Int)+t*(bR:Int) := by
    change ((parikhSum (xs.take j)).1:Int)-(parikhSum (xs.take i)).1= _ at er
    simp only at wR
    omega
  have sb : ((parikhSum block).2:Int)=s*(aB:Int)+t*(bB:Int) := by
    change ((parikhSum (xs.take j)).2:Int)-(parikhSum (xs.take i)).2= _ at eb
    simp only at wB
    omega
  have sub : block ⊆ xs := fun _ hz =>
    (List.take_sublist j xs).subset ((List.drop_sublist i (xs.take j)).subset hz)
  obtain ⟨ra,rb⟩ := sum_inside_two_rays aR aB bR bB block (fun x hz => inside x (sub hz))
  have hpos : 0<d2 (vec (aR,aB)) (vec (bR,bB)) := detPos
  obtain ⟨spos,tpos⟩ :=
    cone_lattice_coefficients_nonnegative (vec (aR,aB)) (vec (bR,bB))
      (vec (parikhSum block)) s t hpos ra rb sr sb
  have jl := List.length_take_of_le (l:=xs) (show j≤xs.length by omega)
  have len : ((xs.take j).drop i).length=j-i := by rw [List.length_drop,jl]
  refine ⟨i,j,s.toNat,t.toNat,ij,jd,by rw [len]; omega,by rw [len]; omega,Int.ofNat_inj.mp ?_,Int.ofNat_inj.mp ?_⟩
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg spos,Int.toNat_of_nonneg tpos] using sr
  · simpa only [Int.ofNat_add,Int.ofNat_mul,Int.toNat_of_nonneg spos,Int.toNat_of_nonneg tpos] using sb

end ILR.G2Jan01

#print axioms ILR.G2Jan01.sum_inside_two_rays
#print axioms ILR.G2Jan01.determinant_budget
#print axioms ILR.G2Jan01.two_ray_original_block
