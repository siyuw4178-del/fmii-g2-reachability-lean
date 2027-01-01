import G2Jan01SparsePaidThreeLines

/-!
The literal state-only theta graph of G2 sparse §1--2. Vertices are actual
Fin states counted once, o=0 and t=1 are the common vertices of the two laps.
The following uses paper's r≥2 branch; large-q parameter selection supplies
it. A one-red return with r=1 has a different last-edge color and is not
included in these state-graph declarations.
-/
namespace ILR.G2Jan01.Sparse

open _root_.G2Jan01.Sparse

structure NatThetaShape (a b r : Nat) : Prop where
  a2 : 2 ≤ a
  b4 : 4 ≤ b
  r2 : 2 ≤ r
  ra : r+2 ≤ a
  rb : 2*r ≤ b

def thetaN (a b r : Nat) := a+b+r-1

def redArc (a b r v w : Nat) : Prop :=
  (v<a ∧ w=v+1) ∨
  (a+b≤v ∧ ((v+1<thetaN a b r ∧ w=v+1) ∨ (v+1=thetaN a b r ∧ w=0)))

def blueArc (a b v w : Nat) : Prop :=
  (v=a ∧ w=0) ∨ (v=1 ∧ w=a+1) ∨ (a+1≤v ∧ v<a+b ∧ w=v+1)

def literalTheta (a b r : Nat) : Graph (thetaN a b r) :=
  ⟨fun v w => decide ((v.val<a ∧ w.val=v.val+1) ∨
     (a+b≤v.val ∧ ((v.val+1<thetaN a b r ∧ w.val=v.val+1) ∨
      (v.val+1=thetaN a b r ∧ w.val=0)))),
   fun v w => decide ((v.val=a ∧ w.val=0) ∨
     (v.val=1 ∧ w.val=a+1) ∨ (a+1≤v.val ∧ v.val<a+b ∧ w.val=v.val+1))⟩

theorem literal_exact_red (a b r : Nat) (v w : Fin (thetaN a b r)) :
    (literalTheta a b r).red v w = true ↔ redArc a b r v.val w.val := by
  simp [literalTheta,redArc]

theorem literal_exact_blue (a b r : Nat) (v w : Fin (thetaN a b r)) :
    (literalTheta a b r).blue v w = true ↔ blueArc a b v.val w.val := by
  simp [literalTheta,blueArc]

theorem red_out_unique (a b r : Nat) {v w w' : Fin (thetaN a b r)}
    (e : (literalTheta a b r).red v w = true)
    (e' : (literalTheta a b r).red v w' = true) : w=w' := by
  apply Fin.ext
  have e := (literal_exact_red a b r v w).mp e
  have e' := (literal_exact_red a b r v w').mp e'
  unfold redArc at e e'
  omega

theorem red_in_unique (a b r : Nat) {v v' w : Fin (thetaN a b r)}
    (e : (literalTheta a b r).red v w = true)
    (e' : (literalTheta a b r).red v' w = true) : v=v' := by
  apply Fin.ext
  have e := (literal_exact_red a b r v w).mp e
  have e' := (literal_exact_red a b r v' w).mp e'
  unfold redArc at e e'
  omega

theorem blue_out_unique (h : NatThetaShape a b r) {v w w' : Fin (thetaN a b r)}
    (e : (literalTheta a b r).blue v w = true)
    (e' : (literalTheta a b r).blue v w' = true) : w=w' := by
  apply Fin.ext
  have e := (literal_exact_blue a b r v w).mp e
  have e' := (literal_exact_blue a b r v w').mp e'
  have := h.a2
  unfold blueArc at e e'
  omega

theorem blue_in_unique (a b r : Nat) {v v' w : Fin (thetaN a b r)}
    (e : (literalTheta a b r).blue v w = true)
    (e' : (literalTheta a b r).blue v' w = true) : v=v' := by
  apply Fin.ext
  have e := (literal_exact_blue a b r v w).mp e
  have e' := (literal_exact_blue a b r v' w).mp e'
  unfold blueArc at e e'
  omega

/-- Having all four colored incoming/outgoing kinds is impossible. Together
with the four uniqueness results this is the exact total degree ≤ 3
statement for state arcs, with a red/blue parallel pair counted separately. -/
theorem no_four_arc_kinds (h : NatThetaShape a b r)
    (v iR iB oR oB : Fin (thetaN a b r))
    (er : (literalTheta a b r).red iR v = true)
    (eb : (literalTheta a b r).blue iB v = true)
    (fr : (literalTheta a b r).red v oR = true)
    (fb : (literalTheta a b r).blue v oB = true) : False := by
  have er := (literal_exact_red a b r iR v).mp er
  have eb := (literal_exact_blue a b r iB v).mp eb
  have fr := (literal_exact_red a b r v oR).mp fr
  have fb := (literal_exact_blue a b r v oB).mp fb
  have := h.a2
  have := h.b4
  unfold redArc at er fr
  unfold blueArc at eb fb
  omega

def rawLabel (a b v : Nat) : Int :=
  if v≤a then (a:Int)-v
  else if v≤a+b then ((v:Int)-a+1)*a-1
  else ((b:Int)+1)*a-1-((v:Int)-(a+b:Nat))

def phaseLabel (a b r v : Nat) : Int := rawLabel a b v % thetaMod a b r

def colorWeight (a : Nat) (red : Bool) : Int := if red then -1 else a

private theorem raw_red_change (h : NatThetaShape a b r) {v w : Fin (thetaN a b r)}
    (e : redArc a b r v.val w.val) :
    rawLabel a b w.val = rawLabel a b v.val - 1 ∨
    rawLabel a b w.val = rawLabel a b v.val - 1 - thetaMod a b r := by
  have ha := h.a2
  have hb := h.b4
  have hr := h.r2
  have hvr : v.val < thetaN a b r := v.isLt
  unfold thetaN at hvr
  rcases e with ⟨hv,hw⟩ | ⟨hv, ⟨__,hw⟩ | ⟨last,hw⟩⟩
  · apply Or.inl
    simp [rawLabel,show v.val≤a by omega,show w.val≤a by omega]
    omega
  · have vw : a < v.val := by omega
    have ww : a < w.val := by omega
    have wb : a+b < w.val := by omega
    apply Or.inl
    by_cases equal : v.val≤a+b
    · have eq : (v.val:Int)=(a:Int)+b := by omega
      simp only [rawLabel,show ¬v.val≤a by omega,show ¬w.val≤a by omega,if_false,equal,
        if_true,show ¬w.val≤a+b by omega]
      rw [eq]
      simp only [Int.ofNat_add]
      rw [show (a:Int)+b-a+1=(b:Int)+1 by omega]
      omega
    · simp [rawLabel,show ¬v.val≤a by omega,show ¬w.val≤a by omega,
        equal,show ¬w.val≤a+b by omega]
      omega
  · apply Or.inr
    unfold thetaN at last
    have eq : (v.val:Int)=(a:Int)+b+r-2 := by omega
    simp only [rawLabel,show ¬v.val≤a by omega,if_false,hw, Nat.zero_le,if_true,
      Int.ofNat_zero,Int.sub_zero]
    by_cases equal : v.val≤a+b
    · have rr : (r:Int)=2 := by omega
      simp only [equal,if_true]
      rw [eq,show (a:Int)+b+r-2-a+1=(b:Int)+1 by omega]
      simp only [thetaMod,Int.add_mul,Int.one_mul]
      omega
    · simp only [equal,if_false]
      rw [eq]
      simp only [thetaMod,Int.ofNat_add,Int.add_mul,Int.one_mul]
      omega

private theorem raw_blue_change (h : NatThetaShape a b r) {v w : Fin (thetaN a b r)}
    (e : blueArc a b v.val w.val) :
    rawLabel a b w.val = rawLabel a b v.val + a := by
  have ha := h.a2
  have hb := h.b4
  rcases e with ⟨hv,hw⟩ | ⟨hv,hw⟩ | ⟨hv,hvb,hw⟩
  · simp [rawLabel,hv,hw]
  · simp [rawLabel,hv,hw,show 1≤a by omega,show a+1≤a+b by omega,Int.add_mul]
    omega
  · have ew : (w.val:Int)=(v.val:Int)+1 := by omega
    simp only [rawLabel, show ¬v.val≤a by omega,show ¬w.val≤a by omega,if_false,
      show v.val≤a+b by omega,show w.val≤a+b by omega,if_true]
    rw [ew,show (v.val:Int)+1-a+1=((v.val:Int)-a+1)+1 by omega,Int.add_mul,Int.one_mul]
    omega

theorem physical_phase_change (h : NatThetaShape a b r) {v w : Fin (thetaN a b r)}
    {c : Bool} (e : edge (literalTheta a b r) c v w = true) :
    phaseLabel a b r w.val = (phaseLabel a b r v.val+colorWeight a c) % thetaMod a b r := by
  cases c
  · have eb : (literalTheta a b r).blue v w = true := e
    have hb := raw_blue_change h ((literal_exact_blue a b r v w).mp eb)
    simp [phaseLabel,colorWeight,hb]
  · have er : (literalTheta a b r).red v w = true := e
    have hr := raw_red_change h ((literal_exact_red a b r v w).mp er)
    rcases hr with same | wrap
    · simp only [phaseLabel,colorWeight,if_true,Int.emod_add_emod,same]
      rw [Int.sub_eq_add_neg]
    · simp only [phaseLabel,colorWeight,if_true,Int.emod_add_emod,wrap,Int.emod_sub_cancel]
      rw [Int.sub_eq_add_neg]

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.literal_exact_red
#print axioms ILR.G2Jan01.Sparse.literal_exact_blue
#print axioms ILR.G2Jan01.Sparse.red_out_unique
#print axioms ILR.G2Jan01.Sparse.red_in_unique
#print axioms ILR.G2Jan01.Sparse.blue_out_unique
#print axioms ILR.G2Jan01.Sparse.blue_in_unique
#print axioms ILR.G2Jan01.Sparse.no_four_arc_kinds
#print axioms ILR.G2Jan01.Sparse.physical_phase_change
