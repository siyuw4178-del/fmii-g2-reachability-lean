import G2W2PathPhaseV23R1
import G2W2CramerV23R1

/-! For every genuine feeder entry of signed G2/W2 §2.3 and every
actual physical endpoint, its diagonal phase test is necessary and
sufficient beyond the finite signed paid path. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}
def EntryWalk (D : Spec m) (k : Fin m) (x : Fin D.A)
    (e w : Fin (sizePetal D k)) (j : Nat) : Prop :=
  ∃ i t : Nat, j=x.val+1+i ∧ j=1+t ∧ Walk (graphPetal D k) (single e) i t w

def PhaseGap (D : Spec m) (k : Fin m) (x : Fin D.A)
    (e w : Fin (sizePetal D k)) (j : Nat) : Int :=
  weight (D.a k) j j-(weight (D.a k) (x.val+1) 1+raw D k w-raw D k e)

theorem entryWalk_phase (D : Spec m) (k : Fin m) (H : Shape D k)
    (x : Fin D.A) (e w : Fin (sizePetal D k)) (j : Nat)
    (p : EntryWalk D k x e w j) :
    (D.q k : Int) ∣ PhaseGap D k x e w j := by
  obtain ⟨i,t,h1,h2,u⟩ := p
  have wAdd : weight (D.a k) j j =
      weight (D.a k) (x.val+1) 1+weight (D.a k) i t := by
    calc
      weight (D.a k) j j = weight (D.a k) (x.val+1+i) (1+t) :=
        (congrArg (fun y => weight (D.a k) y j) h1).trans
          (congrArg (fun y => weight (D.a k) (x.val+1+i) y) h2)
      _ = _ := weight_add (D.a k) (x.val+1) 1 i t
  have eGap : PhaseGap D k x e w j=weight (D.a k) i t+raw D k e-raw D k w := by
    unfold PhaseGap
    omega
  rw [eGap]
  exact phase_div_actual D k H e w u

private theorem suffix_budgets {a b r sR sB : Nat} (u : G2W2ActualBouquetV21.Vertex a b r)
    (ab : 2≤b) (rr : r≤a)
    (sz : match u with
      | .root => sR=0 ∧ sB=0
      | .short _ => sR+G2W2ActualBouquetV21.prefixR u=a ∧ sB+G2W2ActualBouquetV21.prefixB u=1
      | .long _ => sR+G2W2ActualBouquetV21.prefixR u=r ∧ sB+G2W2ActualBouquetV21.prefixB u=b) :
    sR≤a ∧ sB≤b := by
  cases u <;> obtain ⟨h1,h2⟩ := sz <;> omega

theorem phase_entryWalk (D : Spec m) (k : Fin m) (H : Shape D k)
    (x : Fin D.A) (e w : Fin (sizePetal D k)) (j : Nat)
    (hx : x.val<D.a k) (hR : 6*D.a k≤j) (hB : 4*D.b k+2≤j)
    (good : (D.q k : Int) ∣ PhaseGap D k x e w j) :
    EntryWalk D k x e w j := by
  let a := D.a k
  let b := D.b k
  let r := D.r k
  let u := G2W2ActualBouquetV21.decode e
  let v := G2W2ActualBouquetV21.decode w
  let o : Fin (sizePetal D k) := G2W2ActualBouquetV21.encode
    (.root : G2W2ActualBouquetV21.Vertex a b r)
  have od : G2W2ActualBouquetV21.decode o=(.root : G2W2ActualBouquetV21.Vertex a b r) :=
    G2W2ActualBouquetV21.decode_encode _
  obtain ⟨sR,sB,suf,sz⟩ := G2W2ActualBouquetV21.actual_suffix H.b2 u
  have sa : sR≤a ∧ sB≤b := suffix_budgets u H.b2 (Nat.le_of_lt H.r_lt) sz
  have sr : G2W2ActualBouquetV21.Trail u sR sB (G2W2ActualBouquetV21.decode o) := by
    rw [od]
    exact suf
  have raw0 : raw D k o=0 := by
    unfold raw
    rw [od]
    simp [G2W2ActualBouquetV21.prefixR,G2W2ActualBouquetV21.prefixB]
  have delS := phase_div_via_trail D k H e o sr
  rw [raw0,Int.sub_zero] at delS
  let pR := G2W2ActualBouquetV21.prefixR v
  let pB := G2W2ActualBouquetV21.prefixB v
  have rv : r≤a := Nat.le_of_lt H.r_lt
  have pb : pR≤a ∧ pB≤b := G2W2ActualBouquetV21.prefix_bounded rv H.b2 v
  let cR := x.val+1+sR+pR
  let cB := 1+sB+pB
  have cRW : 2*cR≤j := by
    change 6*a≤j at hR
    change x.val<a at hx
    dsimp [cR]
    omega
  have cBW : 2*cB≤j := by
    change 4*b+2≤j at hB
    dsimp [cB]
    omega
  have wc : weight a cR cB=weight a (x.val+1) 1+weight a sR sB+raw D k w := by
    change weight a ((x.val+1+sR)+pR) ((1+sB)+pB)=_
    rw [weight_add,weight_add]
    rfl
  have ne : (a:Int)*((j:Int)-cB)-((j:Int)-cR)=
       PhaseGap D k x e w j-(weight a sR sB+raw D k e) := by
    have xg : (a:Int)*((j:Int)-cB)-((j:Int)-cR)=weight a j j-weight a cR cB := by
      simp only [weight,Int.mul_sub]
      omega
    rw [xg,wc]
    unfold PhaseGap
    change weight a j j-(weight a (x.val+1) 1+weight a sR sB+raw D k w)=
      weight a j j-(weight a (x.val+1) 1+raw D k w-raw D k e)-
        (weight a sR sB+raw D k e)
    omega
  have fit : (D.q k : Int) ∣ (a:Int)*((j:Int)-cB)-((j:Int)-cR) := by
    rw [ne]
    exact Int.dvd_sub good delS
  obtain ⟨g,h,eg,eh⟩ := ILR.G2W2DiagonalV23.nat_saturate
    H.a2 H.r_half H.qpos H.q_def cRW cBW fit
  have pt : G2W2ActualBouquetV21.Trail (.root : G2W2ActualBouquetV21.Vertex a b r)
      (g*a+h*r+pR) (g+h*b+pB) v :=
    G2W2ActualBouquetV21.written_trail (by have aa := H.a2; omega) H.b2 ⟨g,h,rfl,rfl⟩
  have run := G2W2ActualBouquetV21.to_real (suf.join pt)
  rw [G2W2ActualBouquetV21.encode_decode,G2W2ActualBouquetV21.encode_decode] at run
  refine ⟨sR+(g*a+h*r+pR),sB+(g+h*b+pB),?_,?_,run⟩
  · change j=cR+g*a+h*r at eg
    dsimp [cR] at eg
    omega
  · change j=cB+g+h*b at eh
    dsimp [cB] at eh
    omega

theorem real_diagonal_entry_exact (D : Spec m) (k : Fin m) (H : Shape D k)
    (x : Fin D.A) (e w : Fin (sizePetal D k)) (j : Nat)
    (hx : x.val<D.a k) (hR : 6*D.a k≤j) (hB : 4*D.b k+2≤j) :
    EntryWalk D k x e w j ↔ (D.q k : Int) ∣ PhaseGap D k x e w j :=
  ⟨entryWalk_phase D k H x e w j,phase_entryWalk D k H x e w j hx hR hB⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.entryWalk_phase
#print axioms ILR.G2W2SharedV22.phase_entryWalk
#print axioms ILR.G2W2SharedV22.real_diagonal_entry_exact
