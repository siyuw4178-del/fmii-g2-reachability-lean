import G2Jan01W1InputBand

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

theorem span_gen (Ds : List Fiber.G) {v : Fiber.G} (h : v∈Ds) : Span Ds (inc v) := by
  have e : plus (0,0) (inc v)=inc v := by ext <;> simp [plus]
  rw [←e]
  exact Span.add Span.zero h

theorem span_plus {Ds : List Fiber.G} {a b : V} (ha : Span Ds a) (hb : Span Ds b) :
    Span Ds (plus a b) := by
  induction hb with
  | zero =>
    have h : plus a (0,0)=a := by ext <;> simp [plus]
    rwa [h]
  | @add w c hw hc ih =>
    have e : plus a (plus w (inc c))=plus (plus a w) (inc c) := by ext <;> simp [plus,Int.add_assoc]
    rw [e]
    exact Span.add ih hc
  | @sub w c hw hc ih =>
    have e : plus a (minus w (inc c))=minus (plus a w) (inc c) := by ext <;> simp [plus,minus] <;> omega
    rw [e]
    exact Span.sub ih hc

theorem span_neg {Ds : List Fiber.G} {a : V} (ha : Span Ds a) :
    Span Ds (scale (-1) a) := by
  induction ha with
  | zero =>
    have e : scale (-1) (0,0)= (0,0) := by ext <;> simp [scale]
    rw [e]; exact Span.zero
  | @add w c hw hc ih =>
    have e : scale (-1) (plus w (inc c))=minus (scale (-1) w) (inc c) := by ext <;> simp [scale,plus,minus] <;> omega
    rw [e]; exact Span.sub ih hc
  | @sub w c hw hc ih =>
    have e : scale (-1) (minus w (inc c))=plus (scale (-1) w) (inc c) := by ext <;> simp [scale,plus,minus] <;> omega
    rw [e]; exact Span.add ih hc

theorem span_minus {Ds : List Fiber.G} {a b : V} (ha : Span Ds a) (hb : Span Ds b) :
    Span Ds (minus a b) := by
  have e : minus a b=plus a (scale (-1) b) := by ext <;> simp [plus,minus,scale] <;> omega
  rw [e]
  exact span_plus ha (span_neg hb)

theorem span_monotone {A B : List Fiber.G} {w : V}
    (inc : ∀ v∈A, v∈B) (h : Span A w) : Span B w := by
  induction h with
  | zero => exact .zero
  | add _ m ih => exact .add ih (inc _ m)
  | sub _ m ih => exact .sub ih (inc _ m)

def SpanGroup (Ds : List Fiber.G) : AddSubgroup V where
  carrier := {v|Span Ds v}
  zero_mem' := Span.zero
  add_mem' := span_plus
  neg_mem' := by
    intro a ha
    have h := span_neg ha
    change Span Ds (-a)
    have e : scale (-1) a = -a := by ext <;> simp [scale]
    rwa [e] at h

theorem gamma_le_span {G : Graph n} {S : Finset (Fin n)} {Ds : List Fiber.G}
    (all : ∀ x p, CycleInside G S x p → Span Ds (inc (circleVector p))) :
    Gamma G S≤SpanGroup Ds := by
  apply (AddSubgroup.closure_le _).mpr
  rintro v ⟨x,p,h,rfl⟩
  exact all x p h

noncomputable def rootVectors (G : Graph n) (r : Fin n) : List Fiber.G :=
    (rootWords G r).map circleVector

theorem short_root_span {r : Fin n} {p : List (Step n)} (h : Trace G r p r)
    (le : p.length≤2*n) : Span (rootVectors G r) (inc (circleVector p)) := by
  by_cases pos : 0<p.length
  · exact span_gen _ (List.mem_map.mpr ⟨p,(rootWords_spec r p).mpr ⟨h,pos,le⟩,rfl⟩)
  · have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact Span.zero

theorem vec_append (p q : List (Step n)) :
    inc (circleVector (p++q))=plus (inc (circleVector p)) (inc (circleVector q)) := by
  ext <;> simp [inc,circleVector,plus,Int.ofNat_add]

theorem root_vector_difference {r x y : Fin n} {p : List (Step n)}
    (hx : SameSCC G r x) (hy : SameSCC G r y) (tr : Trace G x p y) :
    Span (rootVectors G r)
      (minus (plus (inc (circleVector (shortPath G r x))) (inc (circleVector p)))
        (inc (circleVector (shortPath G r y)))) := by
  induction tr with
  | nil x =>
    have e : minus (plus (inc (circleVector (shortPath G r x))) (inc (circleVector ([] : List (Step n)))))
        (inc (circleVector (shortPath G r x)))=(0,0) := by ext <;> simp [plus,minus,inc,circleVector,redCount,blueCount]
    rw [e]
    exact .zero
  | @cons x z y c p edge tail ih =>
    have hz : SameSCC G r z :=
      ⟨reach_trans hx.1 ⟨_,Trace.cons edge (.nil _)⟩,reach_trans ⟨_,tail⟩ hy.2⟩
    obtain ⟨A,_,aL⟩ := shortPath_budget (same_refl r) hx
    obtain ⟨B,_,bL⟩ := shortPath_budget (same_refl r) hz
    obtain ⟨D,_,dL⟩ := shortPath_budget hz (same_refl r)
    have size : (component G r).card≤n := by simpa using Finset.card_le_card (Finset.subset_univ (component G r))
    have c1 := (A.append (Trace.cons edge (.nil _))).append D
    have c2 := B.append D
    have s1 := short_root_span c1 (by simp; omega)
    have s2 := short_root_span c2 (by simp; omega)
    have edgeSpan := span_minus s1 s2
    have tailSpan := ih hz hy
    have hh := span_plus edgeSpan tailSpan
    have e : minus (plus (inc (circleVector (shortPath G r x))) (inc (circleVector ((c,z)::p))))
        (inc (circleVector (shortPath G r y))) =
      plus
        (minus (inc (circleVector (shortPath G r x++[(c,z)]++shortPath G z r)))
          (inc (circleVector (shortPath G r z++shortPath G z r))))
        (minus (plus (inc (circleVector (shortPath G r z))) (inc (circleVector p)))
          (inc (circleVector (shortPath G r y)))) := by
      have eq : (c,z)::p=[(c,z)]++p := rfl
      rw [eq]
      simp only [vec_append]
      ext <;> simp [plus,minus] <;> omega
    rw [e]
    exact hh

/-- True root loops of ≤2n generate the original signed two-coordinate
SCC lattice, not only its ordinary scalar period. -/
theorem actual_cycle_root_span {r x : Fin n} {p : List (Step n)}
    (same : SameSCC G r x) (cyc : SimpleCycle G x p) :
    Span (rootVectors G r) (inc (circleVector p)) := by
  have h := root_vector_difference same same cyc.2.1
  have e : minus (plus (inc (circleVector (shortPath G r x))) (inc (circleVector p)))
    (inc (circleVector (shortPath G r x)))=inc (circleVector p) := by
    ext <;> simp [plus,minus]
  rwa [e] at h

noncomputable def vectorsAtRoots (G : Graph n) (roots : List (Fin n)) : List Fiber.G :=
    (loopWords G roots).map (fun W=>circleVector W.2)

theorem root_vectors_in_bank (G : Graph n) (roots : List (Fin n)) {r : Fin n} (hr : r∈roots) :
    ∀ v∈rootVectors G r,v∈vectorsAtRoots G roots := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨(r,p),List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,hp,rfl⟩⟩,rfl⟩

theorem bank_covers_gamma (G : Graph n) (roots : List (Fin n))
    (cover : ∀ x p,SimpleCycle G x p→∃ r∈roots,SameSCC G r x) :
    Gamma G Finset.univ≤SpanGroup (vectorsAtRoots G roots) := by
  apply gamma_le_span
  intro x p h
  obtain ⟨r,hr,same⟩ := cover x p h.1
  exact span_monotone (root_vectors_in_bank G roots hr) (actual_cycle_root_span same h.1)

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.actual_cycle_root_span
#print axioms ILR.G2Jan01.W1.bank_covers_gamma
#print axioms ILR.G2Jan01.W1.root_vector_difference
