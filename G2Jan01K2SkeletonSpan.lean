import G2Jan01K2CubicCase33
import G2Jan01K2SkeletonScc

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

theorem span_add_mass (Ds : List Fiber.G) (ys : List Fiber.G) {w : V}
    (h : Span Ds w) (mem : ∀ a∈ys, a∈Ds) : Span Ds (plus w (mass ys)) := by
  induction ys generalizing w with
  | nil =>
    have e : plus w (mass [])=w := by apply Prod.ext <;> simp [plus,mass,inc,parikhSum]
    rwa [e]
  | cons a ys ih =>
    have h1 := Span.add h (mem a (by simp))
    have h2 := ih h1 (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    have e : plus (plus w (inc a)) (mass ys)=plus w (mass (a::ys)) := by
      apply Prod.ext <;> simp [plus,mass,inc,parikhSum,Int.ofNat_add,Int.add_assoc]
    rwa [e] at h2

theorem span_sub_mass (Ds : List Fiber.G) (ys : List Fiber.G) {w : V}
    (h : Span Ds w) (mem : ∀ a∈ys, a∈Ds) : Span Ds (minus w (mass ys)) := by
  induction ys generalizing w with
  | nil =>
    have e : minus w (mass [])=w := by apply Prod.ext <;> simp [minus,mass,inc,parikhSum]
    rwa [e]
  | cons a ys ih =>
    have h1 := Span.sub h (mem a (by simp))
    have h2 := ih h1 (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    have e : minus (minus w (inc a)) (mass ys)=minus w (mass (a::ys)) := by
      apply Prod.ext <;> simp [minus,mass,inc,parikhSum,Int.ofNat_add] <;> omega
    rwa [e] at h2

theorem circleInstance_mass {G : Graph n} (cs : List (Circle G)) :
    mass (cs.map (fun C=>circleVector C.trace))=inc (rSum cs,bSum cs) := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    rw [List.map_cons]
    have he : mass (circleVector C.trace::(cs.map (fun C=>circleVector C.trace)))=
       plus (inc (circleVector C.trace)) (mass (cs.map (fun C=>circleVector C.trace))) := by
      apply Prod.ext <;> simp [mass,inc,plus,parikhSum,Int.ofNat_add]
    rw [he,ih]
    apply Prod.ext <;> simp [plus,inc,circleVector,rSum,bSum,List.sum_cons,Int.ofNat_add]

theorem circleInstance_mem {G : Graph n} (cs : List (Circle G)) :
    ∀ a∈cs.map (fun C=>circleVector C.trace), a∈selectedVectors G (fun _ _=>True) := by
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact (selectedVectors_iff G _ _).mpr ⟨c.root,c.trace,c.simple,True.intro,rfl⟩

/-- Connect independently verified real same-endpoint circle decomposition
to the exact signed lattice used by W2b §3. No nonnegative saturation is
assumed, and the reference and target preserve actual cross-route input. -/
theorem actual_same_end_span {G : Graph n} {u v : Fin n} {p ref back : List (Step n)}
    (old : Trace G u p v) (new : Trace G u ref v) (backward : Trace G v back u) :
    Span (selectedVectors G (fun _ _=>True))
      (minus (inc (redCount p,blueCount p)) (inc (redCount ref,blueCount ref))) := by
  obtain ⟨C,D,r,b⟩ := same_ends_lattice old new backward
  let Ds := selectedVectors G (fun _ _=>True)
  let xs := C.map (fun q=>circleVector q.trace)
  let ys := D.map (fun q=>circleVector q.trace)
  have h1 := span_add_mass Ds xs Span.zero (circleInstance_mem C)
  have h2 := span_sub_mass Ds ys h1 (circleInstance_mem D)
  have e1 : plus (0,0) (mass xs)=mass xs := by apply Prod.ext <;> simp [plus]
  rw [e1] at h2
  have xc : mass xs=inc (rSum C,bSum C) := circleInstance_mass C
  have yd : mass ys=inc (rSum D,bSum D) := circleInstance_mass D
  rw [xc,yd] at h2
  have e : minus (inc (redCount p,blueCount p)) (inc (redCount ref,blueCount ref))=
    minus (inc (rSum C,bSum C)) (inc (rSum D,bSum D)) := Prod.ext r b
  rwa [e]

end ILR.G2Jan01
#print axioms ILR.G2Jan01.actual_same_end_span
