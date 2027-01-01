import G2W2SharedPaidV22
import G2W2BouquetSuffixV23R1

/-! A true walk between arbitrary vertices of the signed W2 bouquet
preserves the claimed determinant-lattice phase. The proof prepends
the actual path from the root and then uses the exact whole-circle
walk classification, rather than postulating a path label. -/
namespace ILR.G2W2SharedV22

open G2W2ActualBouquetV21 in
def raw {m : Nat} (D : Spec m) (k : Fin m) (v : Fin (sizePetal D k)) : Int :=
  (D.a k : Int)*prefixB (G2W2ActualBouquetV21.decode v)-prefixR (G2W2ActualBouquetV21.decode v)

variable {m : Nat}

structure Shape (D : Spec m) (k : Fin m) : Prop where
  a2 : 2≤D.a k
  b2 : 2≤D.b k
  r_lt : D.r k<D.a k
  r_half : 2*D.r k≤D.b k
  q_def : D.q k+D.r k=D.a k*D.b k
  q_wide : D.a k+1<D.q k
  feed : D.a k≤D.A

theorem Shape.qpos {D : Spec m} {k : Fin m} (h : Shape D k) : 0<D.q k := by
  have h' := h.q_wide
  omega

theorem Shape.detInt {D : Spec m} {k : Fin m} (h : Shape D k) :
    (D.q k : Int)=(D.a k : Int)*(D.b k : Int)-(D.r k : Int) := by
  have hi := congrArg Int.ofNat h.q_def
  simp only [Int.ofNat_add,Int.ofNat_mul] at hi
  exact ((Int.sub_eq_iff_eq_add).mpr hi.symm).symm

theorem phi_raw (D : Spec m) (k : Fin m) (v : Fin (sizePetal D k)) :
    phi D k v=raw D k v%(D.q k:Int) := rfl

def weight (a x y : Nat) : Int := (a:Int)*(y:Int)-(x:Int)

theorem weight_add (a x y s t : Nat) :
    weight a (x+s) (y+t)=weight a x y+weight a s t := by
  simp only [weight,Int.ofNat_add,Int.mul_add]
  omega

theorem phase_div_via_trail (D : Spec m) (k : Fin m) (H : Shape D k)
    (e v : Fin (sizePetal D k)) {i j : Nat}
    (p : G2W2ActualBouquetV21.Trail (G2W2ActualBouquetV21.decode e) i j
           (G2W2ActualBouquetV21.decode v)) :
    (D.q k : Int) ∣ weight (D.a k) i j+raw D k e-raw D k v := by
  let a := D.a k
  let b := D.b k
  let r := D.r k
  let w := G2W2ActualBouquetV21.decode v
  let u := G2W2ActualBouquetV21.decode e
  let RR := @G2W2ActualBouquetV21.prefixR a b r
  let BB := @G2W2ActualBouquetV21.prefixB a b r
  obtain ⟨g,h,hr,hb⟩ := G2W2ActualBouquetV21.trail_counts H.b2
    ((G2W2ActualBouquetV21.terminal_prefix u).join p)
  change RR u+i=g*a+h*r+RR w at hr
  change BB u+j=g+h*b+BB w at hb
  have hrZ := congrArg Int.ofNat hr
  have hbZ := congrArg Int.ofNat hb
  simp only [Int.ofNat_add,Int.ofNat_mul] at hrZ hbZ
  have scale := congrArg (fun z : Int => (a:Int)*z) hbZ
  change (a:Int)*((BB u:Int)+j)=(a:Int)*((g:Int)+h*b+BB w) at scale
  refine ⟨(h:Int),?_⟩
  change (a:Int)*j-i+((a:Int)*BB u-RR u)-((a:Int)*BB w-RR w)=D.q k*(h:Int)
  have det : (D.q k:Int)=(a:Int)*b-r := H.detInt
  rw [det,Int.sub_mul]
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at scale hrZ ⊢
  omega

theorem phase_div_actual (D : Spec m) (k : Fin m) (H : Shape D k)
    (e v : Fin (sizePetal D k)) {i j : Nat}
    (p : Walk (graphPetal D k) (single e) i j v) :
    (D.q k : Int) ∣ weight (D.a k) i j+raw D k e-raw D k v := by
  have id := G2W2ActualBouquetV21.encode_decode e
  change Walk (G2W2ActualBouquetV21.graph (D.a k) (D.b k) (D.r k)) (single e) i j v at p
  have p' : Walk
       (G2W2ActualBouquetV21.graph (D.a k) (D.b k) (D.r k))
       (single (G2W2ActualBouquetV21.encode (G2W2ActualBouquetV21.decode e))) i j v := by
    rwa [id]
  exact phase_div_via_trail D k H e v (G2W2ActualBouquetV21.from_real p')

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.phase_div_via_trail
#print axioms ILR.G2W2SharedV22.phase_div_actual
