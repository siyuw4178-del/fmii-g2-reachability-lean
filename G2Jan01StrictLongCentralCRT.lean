import G2Jan01StrictLongCentralMatrix

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m : Nat} {G : Graph (cost d X+m)}

theorem coprime_prod_left (q : Nat) (qs : List Nat)
    (c : ∀ p∈qs,q.Coprime p) : q.Coprime qs.prod := by
  induction qs with
  | nil=>simp
  | cons p qs ih=>
    simp only [List.prod_cons]
    exact (c p (by simp)).mul_right (ih (fun p h=>c p (by simp [h])))

theorem product_dvd_iff (qs : List Nat) (pair : qs.Pairwise Nat.Coprime) (t : Nat) :
    qs.prod∣t ↔ ∀ q∈qs,q∣t := by
  constructor
  · intro h q mem
    exact (List.dvd_prod mem).trans h
  · intro h
    induction qs with
    | nil=>simp
    | cons q qs ih=>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp pair
      have cq := coprime_prod_left q qs a
      have dq := h q (by simp)
      have dt := ih b (fun p hp=>h p (List.mem_cons_of_mem _ hp))
      exact cq.mul_dvd_of_dvd_of_dvd dq dt

/-- Exact modular slope test at a real physical flower. This cancels
only proven invertible factors, not the residue modulo the entire
clock product. -/
theorem slope_phase_iff (q s d t : Nat) (cs : q.Coprime s) (cd : q.Coprime d) :
    (s*(d*t))%q≠0 ↔ ¬q∣t := by
  constructor
  · intro h dv
    apply h
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd dv d) s)
  · intro h z
    have dv : q∣s*(d*t) := Nat.dvd_iff_mod_eq_zero.mpr z
    exact h (cd.dvd_of_dvd_mul_left (cs.dvd_of_dvd_mul_left dv))

/-- Scope of the unproved concrete common-a construction interface.
Each actual right physical state is either a selector/DAG state or
a member of its real theta module. The phase test concerns actual
full-graph walks (both coordinates), and includes every real entry. -/
structure OwnedPhase (G : Graph (cost d X+m)) (qs : List Nat)
    (owner : Fin m→Option Nat) (slope : Nat→Nat) : Prop where
  owned : ∀ v : Fin m,∀ q,owner v=some q→q∈qs
  dagClear : ∀ t,0<t→∀ v : Fin m,owner v=none →
    ¬Walk G (single rootFull) (d+d*t) (d+1+d*t) (v.natAdd (cost d X))
  exactPhase : ∀ t,0<t→∀ q∈qs,
    (∃ v : Fin m,owner v=some q ∧
      Walk G (single rootFull) (d+d*t) (d+1+d*t) (v.natAdd (cost d X))) ↔
        (slope q*(d*t))%q≠0

theorem branch_residues_from_owned (qs : List Nat) (pair : qs.Pairwise Nat.Coprime)
    (owner : Fin m→Option Nat) (slope : Nat→Nat)
    (sInv : ∀ q∈qs,q.Coprime (slope q)) (dInv : ∀ q∈qs,q.Coprime d)
    (O : OwnedPhase G qs owner slope) : BranchResidues G qs.prod := by
  intro t pos
  rw [product_dvd_iff qs pair]
  constructor
  · intro clear q mem
    by_contra h
    have phase := (slope_phase_iff q (slope q) d t (sInv q mem) (dInv q mem)).mpr h
    obtain ⟨v,_,walk⟩ := (O.exactPhase t pos q mem).mpr phase
    exact clear v walk
  · intro all v walk
    cases h : owner v with
    | none=>exact O.dagClear t pos v h walk
    | some q=>
      have mem := O.owned v q h
      have phase := (O.exactPhase t pos q mem).mp ⟨v,h,walk⟩
      exact ((slope_phase_iff q (slope q) d t (sInv q mem) (dInv q mem)).mp phase) (all q mem)

theorem product_pos (qs : List Nat) (positive : ∀ q∈qs,0<q) : 0<qs.prod := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.prod_cons]
    exact Nat.mul_pos (positive q (by simp)) (ih (fun p h=>positive p (List.mem_cons_of_mem _ h)))

/-- Actual finite product lower bound, with common-a selector local
coverage and full physical branch witnesses not assumed away. -/
theorem finite_product_lower (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (qs : List Nat) (pair : qs.Pairwise Nat.Coprime) (positive : ∀ q∈qs,0<q)
    (owner : Fin m→Option Nat) (slope : Nat→Nat)
    (sInv : ∀ q∈qs,q.Coprime (slope q)) (dInv : ∀ q∈qs,q.Coprime d)
    (O : OwnedPhase G qs owner slope) (right : RightAllIsolated G)
    (rank : OutsideRankTwo G) (restr : Restrained G) (poly : OuterPolygonCertified G) (width : WidthTwoCertified G) :
    ∃ (S : FMII.System (cost d X+m) 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ 2 * (d+1+d*qs.prod)≤S.lri h :=
  finite_certified_lower hd fit C A (product_pos qs positive)
    (branch_residues_from_owned qs pair owner slope sInv dInv O) right rank restr poly width

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.product_dvd_iff
#print axioms ILR.G2Jan01.Strict.LongCentral.slope_phase_iff
#print axioms ILR.G2Jan01.Strict.LongCentral.branch_residues_from_owned
#print axioms ILR.G2Jan01.Strict.LongCentral.finite_product_lower

