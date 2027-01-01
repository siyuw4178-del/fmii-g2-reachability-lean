import G2Jan01K2CubicExtreme

namespace ILR.G2Jan01

open Fiber

def swappedGraph (G : Graph n) : Graph n := ⟨G.blue,G.red⟩
def swappedInput (U : InputSupport n) : InputSupport n := ⟨U.blue,U.red⟩
def swappedTrace (p : List (Step n)) : List (Step n) := p.map (fun c=>(!c.1,c.2))
def swappedVector (a : Fiber.G) : Fiber.G := (a.2,a.1)
def swapV (a : V) : V := (a.2,a.1)

theorem graph_swap_twice (G : Graph n) : swappedGraph (swappedGraph G)=G := by cases G; rfl
theorem input_swap_twice (U : InputSupport n) : swappedInput (swappedInput U)=U := by cases U; rfl
theorem trace_swap_twice (p : List (Step n)) : swappedTrace (swappedTrace p)=p := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x; simp [swappedTrace,List.map_map,Function.comp_def] at ih ⊢

@[simp] theorem swap_vertices (p : List (Step n)) : vertices (swappedTrace p)=vertices p := by
  simp [vertices,swappedTrace,List.map_map,Function.comp_def]

@[simp] theorem swap_length (p : List (Step n)) : (swappedTrace p).length=p.length := by simp [swappedTrace]

theorem swap_red (p : List (Step n)) : redCount (swappedTrace p)=blueCount p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨c,v⟩ := a
    cases c <;> simp [swappedTrace,redCount,blueCount] at ih ⊢ <;> omega

theorem swap_blue (p : List (Step n)) : blueCount (swappedTrace p)=redCount p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨c,v⟩ := a
    cases c <;> simp [swappedTrace,redCount,blueCount] at ih ⊢ <;> omega

theorem swap_trace_actual {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (h : Trace G u p w) : Trace (swappedGraph G) u (swappedTrace p) w := by
  induction h with
  | nil v => exact Trace.nil _
  | @cons u v w c p ev tail ih =>
    have e : edge (swappedGraph G) (!c) u v=true := by cases c <;> simpa [edge,swappedGraph] using ev
    exact Trace.cons e ih

theorem swap_simple_actual {G : Graph n} {u : Fin n} {p : List (Step n)}
    (h : SimpleCycle G u p) : SimpleCycle (swappedGraph G) u (swappedTrace p) := by
  exact ⟨by simpa using h.1,swap_trace_actual h.2.1,by simpa using h.2.2⟩

theorem swap_pack (G : Graph n) (pack : PackingAtMostTwo G) : PackingAtMostTwo (swappedGraph G) := by
  intro u v w p q r hp hq hr
  have p' := swap_simple_actual hp
  have q' := swap_simple_actual hq
  have r' := swap_simple_actual hr
  rw [graph_swap_twice] at p' q' r'
  have hm := pack u v w (swappedTrace p) (swappedTrace q) (swappedTrace r) p' q' r'
  simpa only [CirclesMeet,swap_vertices] using hm

theorem swap_totalRed (c : Bool) (p : List (Step n)) : totalRed (!c) (swappedTrace p)=totalBlue c p := by
  cases c <;> simp [totalRed,totalBlue,swap_red]
theorem swap_totalBlue (c : Bool) (p : List (Step n)) : totalBlue (!c) (swappedTrace p)=totalRed c p := by
  cases c <;> simp [totalRed,totalBlue,swap_blue]

theorem swap_inputHit {U : InputSupport n} {c : Bool} {u : Fin n}
    (hit : entry U c u=true) : entry (swappedInput U) (!c) u=true := by
  cases c <;> simpa [entry,swappedInput] using hit

theorem swap_support_oneway {G : Graph n} {U : InputSupport n} {i j : Nat} {v : Fin n}
    (h : inputSet G U i j v=true) : inputSet (swappedGraph G) (swappedInput U) j i v=true := by
  obtain ⟨c,u,p,hit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U i j v).mp h
  exact (inputSet_iff_physical_trace _ _ _ _ _).mpr
    ⟨!c,u,swappedTrace p,swap_inputHit hit,swap_trace_actual tr,
      by rw [swap_totalRed,bb],by rw [swap_totalBlue,rr]⟩

theorem swap_support (G : Graph n) (U : InputSupport n) (i j : Nat) (v : Fin n) :
    inputSet (swappedGraph G) (swappedInput U) j i v=inputSet G U i j v := by
  cases h : inputSet G U i j v
  · cases hh : inputSet (swappedGraph G) (swappedInput U) j i v
    · rfl
    · have bad := swap_support_oneway hh
      rw [graph_swap_twice,input_swap_twice,h] at bad
      contradiction
  · exact swap_support_oneway h

theorem swap_isolation (G : Graph n) (U : InputSupport n) (i j : Nat) (v : Fin n)
    (h : IsPoint (inputSet G U i j) v) : IsPoint (inputSet (swappedGraph G) (swappedInput U) j i) v := by
  intro w
  rw [swap_support]
  exact h w

theorem swap_det (a b : Fiber.G) : detN (swappedVector a) (swappedVector b)= -detN a b := by
  simp only [detN,height,inc,swappedVector]
  omega
theorem swap_height (a b : V) : height (swapV a) (swapV b)= -height a b := by
  simp only [height,swapV]
  omega

theorem swap_circleVector (p : List (Step n)) : circleVector (swappedTrace p)=swappedVector (circleVector p) := by
  apply Prod.ext <;> simp [circleVector,swappedVector,swap_red,swap_blue]
theorem swap_inc (a : Fiber.G) : swapV (inc a)=inc (swappedVector a) := rfl
theorem swap_vector_twice (a : Fiber.G) : swappedVector (swappedVector a)=a := by cases a; rfl
theorem swap_plus (a b : V) : swapV (plus a b)=plus (swapV a) (swapV b) := rfl
theorem swap_minus (a b : V) : swapV (minus a b)=minus (swapV a) (swapV b) := rfl

theorem swap_cycle_mem (G : Graph n) (a : Fiber.G)
    (h : a∈selectedVectors G (fun _ _=>True)) :
    swappedVector a∈selectedVectors (swappedGraph G) (fun _ _=>True) := by
  obtain ⟨u,p,cy,_,eq⟩ := (selectedVectors_iff G _ _).mp h
  subst a
  exact (selectedVectors_iff _ _ _).mpr ⟨u,swappedTrace p,swap_simple_actual cy,True.intro,(swap_circleVector p).symm⟩

theorem swap_span (G : Graph n) {p : V}
    (h : Span (selectedVectors G (fun _ _=>True)) p) :
    Span (selectedVectors (swappedGraph G) (fun _ _=>True)) (swapV p) := by
  induction h with
  | zero => exact Span.zero
  | @add w c hw hc ih =>
    rw [swap_plus,swap_inc]
    exact Span.add ih (swap_cycle_mem G c hc)
  | @sub w c hw hc ih =>
    rw [swap_minus,swap_inc]
    exact Span.sub ih (swap_cycle_mem G c hc)

end ILR.G2Jan01
#print axioms ILR.G2Jan01.swap_pack
#print axioms ILR.G2Jan01.swap_isolation
#print axioms ILR.G2Jan01.swap_span
