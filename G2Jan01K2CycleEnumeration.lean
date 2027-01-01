import G2Jan01K2FiberOneLift
import G2Jan01K2PolarPumps

namespace ILR.G2Jan01

def circleVector (p : List (Step n)) : Fiber.G := (redCount p,blueCount p)

def allSteps (n : Nat) : List (Step n) :=
  [false,true].flatMap (fun c => (List.finRange n).map (fun i => (c,i)))

theorem step_mem_allSteps (s : Step n) : s∈allSteps n := by
  obtain ⟨c,v⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨c,?_,?_⟩
  · cases c <;> simp
  · apply List.mem_map.mpr
    exact ⟨v,by simp [List.finRange],rfl⟩

def allShortWords (n : Nat) : Nat→List (List (Step n))
  | 0 => [[]]
  | k+1 => [] :: (allSteps n).flatMap
       (fun a => (allShortWords n k).map (fun p => a::p))

theorem mem_allShortWords (p : List (Step n)) (k : Nat) (h : p.length≤k) :
    p∈allShortWords n k := by
  induction k generalizing p with
  | zero =>
    have z : p=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    simp [allShortWords]
  | succ k ih =>
    cases p with
    | nil => simp [allShortWords]
    | cons a p =>
      simp only [allShortWords,List.mem_cons,List.cons_ne_nil,false_or]
      apply List.mem_flatMap.mpr
      exact ⟨a,step_mem_allSteps a,List.mem_map.mpr ⟨p,ih _ (by simp at h; omega),rfl⟩⟩

def circleCandidates (n : Nat) : List (Fin n × List (Step n)) :=
  (List.finRange n).flatMap (fun u => (allShortWords n n).map (fun p => (u,p)))

theorem mem_circleCandidates (G : Graph n) (u : Fin n) (p : List (Step n))
    (h : SimpleCycle G u p) : (u,p)∈circleCandidates n := by
  apply List.mem_flatMap.mpr
  exact ⟨u,by simp [List.finRange],List.mem_map.mpr ⟨p,mem_allShortWords p n h.length_le,rfl⟩⟩

/-- Finite complete enumeration of the literal real cycles of a given
original graph. The predicate may select actual complement or SCC cycles;
no candidate outside this graph is introduced. -/
noncomputable def selectedCycles (G : Graph n) (P : Fin n→List (Step n)→Prop) :
    List (Fin n × List (Step n)) := by
  classical
  exact (circleCandidates n).filter (fun c => decide (SimpleCycle G c.1 c.2 ∧ P c.1 c.2))

theorem selectedCycles_iff (G : Graph n) (P : Fin n→List (Step n)→Prop)
    (u : Fin n) (p : List (Step n)) :
    (u,p)∈selectedCycles G P ↔ SimpleCycle G u p ∧ P u p := by
  classical
  rw [selectedCycles,List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨mem_circleCandidates G u p h.1,decide_eq_true h⟩

noncomputable def selectedVectors (G : Graph n) (P : Fin n→List (Step n)→Prop) :
    List Fiber.G := (selectedCycles G P).map (fun c=>circleVector c.2)

theorem selectedVectors_iff (G : Graph n) (P : Fin n→List (Step n)→Prop) (v : Fiber.G) :
    v∈selectedVectors G P ↔ ∃ u p, SimpleCycle G u p ∧ P u p ∧ v=circleVector p := by
  classical
  rw [selectedVectors,List.mem_map]
  constructor
  · rintro ⟨⟨u,p⟩,mem,rfl⟩
    obtain ⟨cy,r⟩ := (selectedCycles_iff G P u p).mp mem
    exact ⟨u,p,cy,r,rfl⟩
  · rintro ⟨u,p,cy,r,rfl⟩
    exact ⟨(u,p),(selectedCycles_iff G P u p).mpr ⟨cy,r⟩,rfl⟩

theorem cycleVector_pos {G : Graph n} {u : Fin n} {p : List (Step n)}
    (h : SimpleCycle G u p) : 0<Fiber.len (Fiber.inc (circleVector p)) := by
  have pp := h.1
  have eq := counts_length p
  simp only [Fiber.len,Fiber.inc,circleVector]
  omega

theorem cycleVector_le {G : Graph n} {u : Fin n} {p : List (Step n)}
    (h : SimpleCycle G u p) : (circleVector p).1+(circleVector p).2≤n := by
  simpa [circleVector,counts_length] using h.length_le

theorem selectedVectors_budget (G : Graph n) (P : Fin n→List (Step n)→Prop) :
    Fiber.GenBudget n (selectedVectors G P) := by
  intro v hv
  obtain ⟨u,p,h,_,rfl⟩ := (selectedVectors_iff G P v).mp hv
  exact cycleVector_le h

end ILR.G2Jan01
#print axioms ILR.G2Jan01.selectedCycles_iff
#print axioms ILR.G2Jan01.selectedVectors_iff
#print axioms ILR.G2Jan01.selectedVectors_budget
