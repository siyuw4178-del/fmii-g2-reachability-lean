import G2Jan01W1RootPeriodBridge

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

abbrev LoopWord (n : Nat) := Fin n × List (Step n)
def loopLen (W : LoopWord n) : Nat := W.2.length
def loopGcd (Ws : List (LoopWord n)) : Nat := (Ws.map loopLen).foldr Nat.gcd 0

def ActualLoop (G : Graph n) (u : Fiber.G) (x : Fin n) (base : List (Step n)) (W : LoopWord n) : Prop :=
    Trace (zeroGraph G u) W.1 W.2 W.1 ∧ W.1∈x::vertices base ∧ 0<W.2.length ∧ W.2.length≤2*n

noncomputable def loopWords (G : Graph n) (roots : List (Fin n)) : List (LoopWord n) :=
    roots.flatMap (fun r=>(rootWords G r).map (fun p=>(r,p)))

theorem loopWords_spec (G : Graph n) (roots : List (Fin n)) (W : LoopWord n) :
    W∈loopWords G roots ↔ W.1∈roots ∧ Trace G W.1 W.2 W.1 ∧ 0<W.2.length ∧ W.2.length≤2*n := by
  constructor
  · intro h
    obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp m
    rw [←e]
    exact ⟨hr,(rootWords_spec r p).mp hp⟩
  · rintro ⟨hr,hp⟩
    exact List.mem_flatMap.mpr ⟨W.1,hr,List.mem_map.mpr ⟨W.2,(rootWords_spec _ _).mpr hp,rfl⟩⟩

theorem dvd_gcd_of_all (a : Nat) (ls : List Nat) (h : ∀ b∈ls,a∣b) :
    a∣ls.foldr Nat.gcd 0 := by
  induction ls with
  | nil => exact dvd_zero _
  | cons b ls ih =>
    exact Nat.dvd_gcd (h b (by simp)) (ih (fun c hc=>h c (List.mem_cons_of_mem _ hc)))

theorem loopGcd_div_root (G : Graph n) (roots : List (Fin n)) {r : Fin n} (mem : r∈roots) :
    loopGcd (loopWords G roots)∣rootGcd G r := by
  apply dvd_gcd_of_all
  intro b hb
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  apply gcd_dvd_mem
  have h : (r,p)∈loopWords G roots :=
    List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  exact List.mem_map.mpr ⟨(r,p),h,rfl⟩

/-- Actual rooted connectivity of the cycle-erasure decomposition ensures
that every removed cycle has some surviving base vertex in its original
SCC. It need not have a base intersection with that cycle itself. -/
theorem removed_circle_scc_anchor {x y : Fin n} {p : List (Step n)}
    (D : Decomposition G x y p) (C : Circle G) (hC : C∈D.circles) :
    ∃ r∈x::vertices D.base, SameSCC G r C.root := by
  apply D.linked (fun C => ∃ r∈x::vertices D.base,SameSCC G r C.root) _ _ C hC
  · intro A _ hm
    obtain ⟨r,hr,ha⟩ := hm
    exact ⟨r,hr,same_symm (circle_state_same A r ha)⟩
  · intro A _ B _ adj ha
    obtain ⟨r,hr,s⟩ := ha
    exact ⟨r,hr,same_trans s (meeting_same_components adj)⟩

/-- Shared loop-bank divisibility from actual removed circles and a single
state path, rather than a guessed abstract modulus. -/
theorem removed_sum_dvd (cs : List (Circle G)) {d : Nat}
    (all : ∀ C∈cs,d∣C.trace.length) : d∣rSum cs+bSum cs := by
  induction cs with
  | nil => exact dvd_zero _
  | cons C cs ih =>
    have a := all C (by simp)
    have b := ih (fun D hD=>all D (List.mem_cons_of_mem _ hD))
    have h := dvd_add a b
    have eq := counts_length C.trace
    unfold rSum bSum at *
    simp only [List.map_cons,List.sum_cons]
    convert h using 1
    omega

structure Template (G : Graph n) (u : Fiber.G) (x y : Fin n) (old : List (Step n)) (P : Nat) where
    base : List (Step n)
    loops : List (LoopWord n)
    actual : Trace G x base y
    sameHeight : detWalk u base=detWalk u old
    leOld : base.length≤old.length
    available : ∀ W∈loops, ActualLoop G u x base W
    congr : loopGcd loops∣old.length-base.length
    period : base.length<old.length → loopGcd loops∣P

def RootPeriodCover (G : Graph n) (u : Fiber.G) (h : Fin n→Int) (P : Nat) : Prop :=
  ∀ r x (p : List (Step n)), SameSCC (zeroReducedGraph G u h) r x →
    SimpleCycle (zeroReducedGraph G u h) x p → rootGcd (zeroGraph G u) r∣P

theorem canonical_root_cover (hn : ReducedNonnegative G u h) (up : Primitive u) :
    RootPeriodCover G u h (directionBank (canonicalBank G u)*dirLen u) :=
    fun _ _ _ same cyc=>rootGcd_zeroBank hn up same cyc

/-- A zero-reduced stretch has a true simple reference path of ≤n-1
edges. All the original removed loops are paid by short root generators
at surviving actual vertices. Every generator is insertable in the
reference without changing endpoints or signed height. -/
theorem zero_stretch_template {h : Fin n→Int} {P : Nat}
    (cover : RootPeriodCover G u h P)
    {x y : Fin n} {p : List (Step n)} (tr : Trace (zeroReducedGraph G u h) x p y) :
    ∃ T : Template G u x y p P,T.base.length+1≤n := by
  obtain ⟨D⟩ := decompose tr
  let bank := loopWords (zeroGraph G u) (x::vertices D.base)
  have same : detWalk u D.base=detWalk u p := by
    have f := zeroReduced_trace_cost tr
    have e := zeroReduced_trace_cost D.baseTrace
    omega
  have eq : p.length=D.base.length+(rSum D.circles+bSum D.circles) := by
    have r := D.exactRed
    have b := D.exactBlue
    have cp := counts_length p
    have cb := counts_length D.base
    omega
  have allLoops : ∀ W∈bank,ActualLoop G u x D.base W := by
    intro W hW
    have hh := (loopWords_spec _ _ W).mp hW
    exact ⟨hh.2.1,hh.1,hh.2.2.1,hh.2.2.2⟩
  have cycleDiv : ∀ C∈D.circles, loopGcd bank∣C.trace.length := by
    intro C hC
    obtain ⟨r,hr,sa⟩ := removed_circle_scc_anchor D C hC
    have d1 := loopGcd_div_root (zeroGraph G u) _ hr
    have hs := reduced_same_canonical sa
    have cyG := subgraph_cycle (zeroReduced_sub G u h) C.simple
    have z := zeroReduced_trace_cost C.simple.2.1
    have cyZ := zero_cycle_lift cyG (by omega : detWalk u C.trace=0)
    exact dvd_trans d1 (rootGcd_cycle hs cyZ)
  have congr : loopGcd bank∣p.length-D.base.length := by
    rw [show p.length-D.base.length=rSum D.circles+bSum D.circles by omega]
    exact removed_sum_dvd _ cycleDiv
  have period : D.base.length<p.length → loopGcd bank∣P := by
    intro large
    have existsC : ∃ C,C∈D.circles := by
      cases hc : D.circles with
      | nil =>
        rw [hc] at eq
        simp [rSum,bSum] at eq
        omega
      | cons C cs => exact ⟨C,by simp⟩
    obtain ⟨C,hC⟩ := existsC
    obtain ⟨r,hr,hs⟩ := removed_circle_scc_anchor D C hC
    exact dvd_trans (loopGcd_div_root (zeroGraph G u) _ hr) (cover r C.root C.trace hs C.simple)
  let T : Template G u x y p P :=
    ⟨D.base,bank,subgraph_trace (zeroReduced_sub G u h) D.baseTrace,same,by omega,allLoops,congr,period⟩
  have bl := nodup_length_le_fin D.baseNodup
  have le : T.base.length+1≤n := by simpa [T,Nat.add_comm] using bl
  exact ⟨T,le⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.zero_stretch_template
#print axioms ILR.G2Jan01.W1.removed_circle_scc_anchor
#print axioms ILR.G2Jan01.W1.canonical_root_cover
