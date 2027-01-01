import G2Jan01SparseTopologyFinal
import G2Jan01W1FinalModel
import G2Jan01K2FinalFVS
import G2Jan01PackingOneSharp
import ILRMathlib.RealMatrixBridge

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton
variable {n : Nat}

def inCount (R : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (Finset.univ.filter (fun u => R u v=true)).card

def outCount (R : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (Finset.univ.filter (fun u => R v u=true)).card

/-- The actual colored oriented state edges are counted, not distinct
undirected neighbors. A loop contributes to both in and out; a red and
blue arc on the same ordered pair are distinct. Input arcs are not states. -/
def physicalDegree (G : Graph n) (v : Fin n) : Nat :=
  inCount G.red v + inCount G.blue v + outCount G.red v + outCount G.blue v

def DegreeThree (G : Graph n) : Prop := ∀ v,physicalDegree G v≤3

def ColorInOutUnique (G : Graph n) : Prop :=
  OutUnique G.red ∧ InUnique G.red ∧ OutUnique G.blue ∧ InUnique G.blue

theorem inCount_le_one {R : Fin n→Fin n→Bool} (h : InUnique R) (v : Fin n) :
    inCount R v≤1 := by
  unfold inCount
  apply Finset.card_le_one.mpr
  intro u hu w hw
  exact h v u w (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2

theorem outCount_le_one {R : Fin n→Fin n→Bool} (h : OutUnique R) (v : Fin n) :
    outCount R v≤1 := by
  unfold outCount
  apply Finset.card_le_one.mpr
  intro u hu w hw
  exact h v u w (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2

theorem inCount_positive_iff (R : Fin n→Fin n→Bool) (v : Fin n) :
    0 < inCount R v ↔ ∃ u,R u v=true := by
  rw [inCount,Finset.card_pos]
  simp [Finset.Nonempty]

theorem outCount_positive_iff (R : Fin n→Fin n→Bool) (v : Fin n) :
    0<outCount R v ↔ ∃ u,R v u=true := by
  rw [outCount,Finset.card_pos]
  simp [Finset.Nonempty]

theorem restrained_iff_numeric (G : Graph n) :
    Restrained G ↔ ColorInOutUnique G ∧ DegreeThree G := by
  constructor
  · rintro ⟨ro,ri,bo,bi,noFour⟩
    refine ⟨⟨ro,ri,bo,bi⟩,?_⟩
    intro v
    have rI := inCount_le_one ri v
    have bI := inCount_le_one bi v
    have rO := outCount_le_one ro v
    have bO := outCount_le_one bo v
    by_contra h
    have hsum : 3 < inCount G.red v+inCount G.blue v+outCount G.red v+outCount G.blue v := by
      simpa only [physicalDegree,not_le] using h
    obtain ⟨iR,er⟩ := (inCount_positive_iff G.red v).mp (by omega)
    obtain ⟨iB,eb⟩ := (inCount_positive_iff G.blue v).mp (by omega)
    obtain ⟨oR,fr⟩ := (outCount_positive_iff G.red v).mp (by omega)
    obtain ⟨oB,fb⟩ := (outCount_positive_iff G.blue v).mp (by omega)
    exact noFour v iR iB oR oB er eb fr fb
  · rintro ⟨⟨ro,ri,bo,bi⟩,deg⟩
    refine ⟨ro,ri,bo,bi,?_⟩
    intro v iR iB oR oB er eb fr fb
    have rI := (inCount_positive_iff G.red v).mpr ⟨iR,er⟩
    have bI := (inCount_positive_iff G.blue v).mpr ⟨iB,eb⟩
    have rO := (outCount_positive_iff G.red v).mpr ⟨oR,fr⟩
    have bO := (outCount_positive_iff G.blue v).mpr ⟨oB,fb⟩
    have cap := deg v
    unfold physicalDegree at cap
    omega

/-- This is the literal single-channel input, not merely a single nonzero
column after combining two supports. The first real matrix entry is e1. -/
def SingleRedFirst (S : FMII.System n 1) : Prop :=
  (∀ v i,S.B₁ v i=if v.val=0 then 1 else 0) ∧ (∀ v i,S.B₂ v i=0)

def StrictGraphCore (G : Graph n) : Prop :=
  ClassA G ∧ WeaklyConnected G ∧ ColorInOutUnique G ∧ DegreeThree G

/-- Distinct discrete certificates. PolygonOrder is the noncrossing
convex-boundary ordering certificate: no four alternating endpoints.
WidthTwoCertified separately supplies a true finite tree of bags.
No equivalence between these two notions is asserted, and no topological
embedding theorem is being assumed in this definition. -/
def OuterPolygonCertified (G : Graph n) : Prop := Nonempty (PolygonOrder G)

def StrictGraphCertified (G : Graph n) : Prop :=
  StrictGraphCore G ∧ OuterPolygonCertified G ∧ WidthTwoCertified G

def StrictSystemCore (S : FMII.System n 1) : Prop :=
  SingleRedFirst S ∧ StrictGraphCore S.graph

def StrictSystemCertified (S : FMII.System n 1) : Prop :=
  SingleRedFirst S ∧ StrictGraphCertified S.graph

theorem certified_implies_core {S : FMII.System n 1} (h : StrictSystemCertified S) :
    StrictSystemCore S := ⟨h.1,h.2.1⟩

theorem core_implies_A {S : FMII.System n 1} (h : StrictSystemCore S) :
    ClassA S.graph := h.2.1

theorem single_red_first_support (S : FMII.System n 1) (h : SingleRedFirst S) (np : 0<n) :
    S.inputs = (fun _ => (⟨single (⟨0,np⟩ : Fin n),empty⟩ : InputSupport n)) := by
  funext i
  change (⟨_,_⟩ : InputSupport n)=_
  congr 1
  · funext v
    by_cases z : v.val=0
    · have e : v=(⟨0,np⟩ : Fin n) := Fin.ext z
      simp [FMII.support,h.1,z,e,single]
    · have e : v≠(⟨0,np⟩ : Fin n) := fun q=>z (congrArg Fin.val q)
      simp [FMII.support,h.1,z,e,single]
  · funext v
    simp [FMII.support,h.2,empty]

theorem graph_locally_reachable (S : FMII.System n 1) (h : S.LocallyReachable) :
    LocallyReachable S.graph S.inputs := by
  obtain ⟨N,hN,hC⟩ := h
  exact ⟨N,(S.cone_iff N hN).mp hC⟩

/-- Inherited upper on the weaker core, hence valid also for any stricter
outerplanar/width-two intersection. The input, connectivity and physical
restrictions are not needed to improve this pre-existing bound. -/
theorem strict_core_packing_lri_upper (S : FMII.System n 1) (h : S.LocallyReachable)
    (C : StrictSystemCore S) (k : Nat) (pack : PackingBound S.graph k)
    (np : 0<n) (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1) :
    S.lri h≤classA_cap n k := by
  have bound := classA_locally_reachable_upper S.graph (core_implies_A C) k pack np subcritical
    S.inputs (graph_locally_reachable S h)
  exact S.lri_min h _ bound.1 ((S.cone_iff _ bound.1).mpr bound)

theorem strict_core_fvs_lri_upper (S : FMII.System n 1) (h : S.LocallyReachable)
    (C : StrictSystemCore S) (k : Nat) (fb : FeedbackBound S.graph k)
    (np : 0<n) (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1) :
    S.lri h≤classA_cap n k :=
  strict_core_packing_lri_upper S h C k (feedback_packing S.graph k fb) np subcritical

theorem strict_certified_packing_lri_upper (S : FMII.System n 1) (h : S.LocallyReachable)
    (C : StrictSystemCertified S) (k : Nat) (pack : PackingBound S.graph k)
    (np : 0<n) (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1) :
    S.lri h≤classA_cap n k :=
  strict_core_packing_lri_upper S h (certified_implies_core C) k pack np subcritical

theorem strict_certified_fvs_lri_upper (S : FMII.System n 1) (h : S.LocallyReachable)
    (C : StrictSystemCertified S) (k : Nat) (fb : FeedbackBound S.graph k)
    (np : 0<n) (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1) :
    S.lri h≤classA_cap n k :=
  strict_core_fvs_lri_upper S h (certified_implies_core C) k fb np subcritical

/-- Same n, not a simulation with additional states. Feasible lower
values are separated from any claimed supremum or asymptotic value. -/
def PackingFeasible (C : FMII.System n 1→Prop) (k N : Nat) : Prop :=
  ∃ (S : FMII.System n 1) (h : S.LocallyReachable),
    C S ∧ PackingBound S.graph k ∧ N≤S.lri h

def FeedbackFeasible (C : FMII.System n 1→Prop) (k N : Nat) : Prop :=
  ∃ (S : FMII.System n 1) (h : S.LocallyReachable),
    C S ∧ FeedbackBound S.graph k ∧ N≤S.lri h

theorem feasible_packing_mono {C D : FMII.System n 1→Prop} (incl : ∀ S,C S→D S)
    {k j N M : Nat} (hk : k≤j) (hn : M≤N) (w : PackingFeasible C k N) :
    PackingFeasible D j M := by
  obtain ⟨S,h,hC,p,hl⟩ := w
  exact ⟨S,h,incl S hC,fun cs disj=>(p cs disj).trans hk,hn.trans hl⟩

theorem feasible_feedback_mono {C D : FMII.System n 1→Prop} (incl : ∀ S,C S→D S)
    {k j N M : Nat} (hk : k≤j) (hn : M≤N) (w : FeedbackFeasible C k N) :
    FeedbackFeasible D j M := by
  obtain ⟨S,h,hC,⟨H,card,hit⟩,hl⟩ := w
  exact ⟨S,h,incl S hC,⟨H,card.trans hk,hit⟩,hn.trans hl⟩

theorem strict_feedback_in_packing {C : FMII.System n 1→Prop} {k N : Nat}
    (h : FeedbackFeasible C k N) : PackingFeasible C k N := by
  obtain ⟨S,lr,hC,fb,hl⟩ := h
  exact ⟨S,lr,hC,feedback_packing S.graph k fb,hl⟩

end ILR.G2Jan01.Strict

#print axioms ILR.G2Jan01.Strict.restrained_iff_numeric
#print axioms ILR.G2Jan01.Strict.single_red_first_support
#print axioms ILR.G2Jan01.Strict.strict_certified_packing_lri_upper
#print axioms ILR.G2Jan01.Strict.strict_certified_fvs_lri_upper
#print axioms ILR.G2Jan01.Strict.feasible_packing_mono
#print axioms ILR.G2Jan01.Strict.feasible_feedback_mono
#print axioms ILR.G2Jan01.Strict.strict_feedback_in_packing

