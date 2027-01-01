import G2W2RealSaturationV24R3
import G2W2ResidueVerticesV25R2

/-! Signed G2/W2 §2.3's genuine endpoint set after deleting edges.
It concerns the already constructed and verified feeder graph; the
candidate entry is an actual coordinate and physical state. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

theorem spectrum_congr (D : Spec m) (k : Fin m) {x y : Int}
    (eq : x%(D.q k:Int)=y%(D.q k:Int)) : inSpectrum D k x ↔ inSpectrum D k y := by
  unfold inSpectrum
  rw [eq]

private theorem neg_mod_congr {q x y : Int} (e : x%q=y%q) : (-x)%q=(-y)%q := by
  calc
    (-x)%q = (q-x)%q := Int.neg_emod_eq_sub_emod
    _ = (q-x%q)%q := (Int.sub_emod_emod _ _ _).symm
    _ = (q-y%q)%q := by rw [e]
    _ = (q-y)%q := Int.sub_emod_emod _ _ _
    _ = (-y)%q := Int.neg_emod_eq_sub_emod.symm

theorem phase_gap_exact (D : Spec m) (k : Fin m) (x : Fin D.A)
    (e w : Fin (sizePetal D k)) (j : Nat) :
    (D.q k:Int)∣PhaseGap D k x e w j ↔
      (-xi D k x e)%(D.q k:Int)=(phi D k w-weight (D.a k) j j)%(D.q k:Int) := by
  have negXi := neg_mod_congr (xi_mod_raw D k x e)
  have normXi : -((D.a k:Int)-1-(x.val:Int)-raw D k e) =
      raw D k e-weight (D.a k) (x.val+1) 1 := by
    unfold weight
    rw [Int.ofNat_add]
    change _=raw D k e-((D.a k:Int)*(1:Int)-((x.val:Int)+1))
    rw [Int.mul_one]
    omega
  rw [normXi] at negXi
  rw [negXi,phi_raw,Int.emod_sub_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]
  have ident : PhaseGap D k x e w j=
      raw D k e-weight (D.a k) (x.val+1) 1-(raw D k w-weight (D.a k) j j) := by
    unfold PhaseGap
    omega
  rw [ident]

theorem actual_diagonal_petal_iff_miss (D : Spec m) (k : Fin m) (H : Shape D k)
    (w : Fin (sizePetal D k)) (j : Nat) (hR : 6*D.a k≤j) (hB : 4*D.b k+2≤j) :
    PaidPetal D k w j j ↔ ¬inSpectrum D k (phi D k w-weight (D.a k) j j) := by
  constructor
  · rintro ⟨x,e,i,t,jump,a,b,walk⟩
    have phase := entryWalk_phase D k H x e w j ⟨i,t,a,b,walk⟩
    have eq := (phase_gap_exact D k x e w j).mp phase
    intro mem
    exact jump.2 ((spectrum_congr D k eq).mpr mem)
  · intro absent
    let z := phi D k w-weight (D.a k) j j
    obtain ⟨x,e,feed,cover⟩ := true_feeder_residue_cover D k H (-z)
    have ne := neg_mod_congr cover
    simp only [Int.neg_neg] at ne
    have jump : Jump D k x e := ⟨feed,fun bad => absent ((spectrum_congr D k ne).mp bad)⟩
    have hh := (phase_gap_exact D k x e w j).mpr ne
    obtain ⟨i,t,a,b,walk⟩ := phase_entryWalk D k H x e w j feed hR hB hh
    exact ⟨x,e,i,t,jump,a,b,walk⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.phase_gap_exact
#print axioms ILR.G2W2SharedV22.actual_diagonal_petal_iff_miss
