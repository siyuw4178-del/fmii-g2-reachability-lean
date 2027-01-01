import G2Jan01W1HeightStable

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G R : Graph n} {u : Fiber.G}

/-- All original internal edges in every actually cyclic component of
a chosen route graph are retained. A route may delete other SCCs and
unselected crossings; its original SCC loops are never truncated. -/
def FullAtCyclic (R G : Graph n) : Prop :=
  ∀ r (p : List (Step n)),Trace R r p r → 0<p.length →
    ∀ c x y, SameSCC G r x → SameSCC G r y→edge G c x y=true→edge R c x y=true

theorem complete_component_trace {r : Fin n}
    (full : ∀ c x y, SameSCC G r x → SameSCC G r y→edge G c x y=true→edge R c x y=true)
    {x y : Fin n} {p : List (Step n)}
    (hx : SameSCC G r x) (hy : SameSCC G r y) (tr : Trace G x p y) :
    Trace R x p y := by
  induction tr with
  | nil x => exact .nil _
  | @cons x z y c p e tail ih =>
    have hz : SameSCC G r z :=
      ⟨reach_trans hx.1 ⟨_,Trace.cons e (.nil _)⟩,reach_trans ⟨_,tail⟩ hy.2⟩
    exact .cons (full c x z hx hz e) (ih hz hy)

theorem zeroGraph_sub_of_sub (sub : Subgraph R G) :
    Subgraph (zeroGraph R u) (zeroGraph G u) := by
  intro c x y e
  obtain ⟨e,p,hp,z⟩ := (zeroGraph_spec R u c x y).mp e
  exact (zeroGraph_spec G u c x y).mpr ⟨sub c x y e,p,subgraph_trace sub hp,z⟩

/-- Original full-graph directional bank pays every genuine cyclic
zero SCC of a complete-input-route subgraph, even if the original
graph contains incompatible or unrelated SCCs elsewhere. -/
theorem original_bank_route_cover (sub : Subgraph R G) (full : FullAtCyclic R G)
    {h : Fin n→Int} (hn : ReducedNonnegative R u h) (up : Primitive u) :
    RootPeriodCover R u h (directionBank (canonicalBank G u)*dirLen u) := by
  intro r x p same cyc
  have sr : SameSCC (zeroGraph R u) r x := reduced_same_canonical same
  have sR : SameSCC R r x := zero_same_original sr
  have cyR := subgraph_cycle (zeroReduced_sub R u h) cyc
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sR
  have fullR := full r (a++p++b) ((ha.append cyR.2.1).append hb) (by
    have := cyc.1
    simp only [List.length_append]
    omega)
  have originalFace : OneSided G u r := Or.inl (by
    intro x q tr sx
    have t := complete_component_trace fullR sx sx tr
    have h := trace_reduced_nonnegative h hn t
    omega)
  have eq := zeroReduced_trace_cost cyc.2.1
  have cyZR := zero_cycle_lift cyR (by omega : detWalk u p=0)
  let C : Circle (zeroGraph G u) := ⟨x,p,subgraph_cycle (zeroGraph_sub_of_sub sub) cyZR⟩
  have sZ : SameSCC (zeroGraph G u) r x := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := sr
    exact ⟨⟨a,subgraph_trace (zeroGraph_sub_of_sub sub) ha⟩,
      ⟨b,subgraph_trace (zeroGraph_sub_of_sub sub) hb⟩⟩
  have inside : CircleRegion (component (zeroGraph G u) r) C :=
    fun v hv => (component_mem _ _).mpr (same_trans sZ (circle_state_same C v hv))
  have eligible : EligibleZero G u r := ⟨originalFace,C,inside⟩
  have divRG : rootGcd (zeroGraph R u) r∣rootGcd (zeroGraph G u) r := by
    apply dvd_gcd_of_all
    intro m hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨tr,pos,len⟩ := (rootWords_spec r q).mp hq
    have qG := subgraph_trace (zeroGraph_sub G u) tr
    have qR := complete_component_trace fullR (same_refl r) (same_refl r) qG
    have height0 := zero_closed_height originalFace (same_refl r) tr
    exact rootGcd_short_loop (zero_closed_trace qR height0) len
  have divPeriod := rootGcd_div_directionPeriod (zeroGraph G u) r u up
    (zero_component_all originalFace (same_refl r))
  obtain ⟨B,hB,_,_,fee,_⟩ := canonical_zero_cover r eligible
  have bd : B.fee∣directionBank (canonicalBank G u) :=
    bankLCM_dvd (List.mem_map.mpr ⟨B,hB,rfl⟩ : B.fee∈(canonicalBank G u).map Bill.fee)
  rw [fee] at bd
  exact dvd_trans divRG (dvd_trans divPeriod (Nat.mul_dvd_mul bd (dvd_refl _)))

/-- Exact route graph: retain every original intra-SCC edge belonging
to a visited original SCC, and only the actual chosen cross-SCC edges. -/
def RouteKeeps (G : Graph n) (seed : Fin n) (path : List (Step n))
    (c : Bool) (a b : Fin n) : Prop :=
  edge G c a b=true ∧
    ((SameSCC G a b ∧ ∃ z∈seed::vertices path,SameSCC G a z) ∨ (a,c,b)∈edges seed path)

noncomputable def routeGraph (G : Graph n) (seed : Fin n) (path : List (Step n)) : Graph n := by
  classical
  exact ⟨fun a b => decide (RouteKeeps G seed path true a b),
    fun a b => decide (RouteKeeps G seed path false a b)⟩

theorem routeGraph_spec (G : Graph n) (seed : Fin n) (path : List (Step n)) (c : Bool) (a b : Fin n) :
    edge (routeGraph G seed path) c a b=true↔RouteKeeps G seed path c a b := by
  classical
  cases c <;> simp [routeGraph,edge]

theorem routeGraph_sub (G : Graph n) (seed : Fin n) (path : List (Step n)) :
    Subgraph (routeGraph G seed path) G :=
  fun c a b h=>((routeGraph_spec G seed path c a b).mp h).1

theorem edge_source_seen {x a b : Fin n} {p : List (Step n)} {c : Bool}
    (h : (a,c,b)∈edges x p) : a∈x::vertices p := by
  induction p generalizing x with
  | nil => simp [edges] at h
  | cons k p ih =>
    rcases k with ⟨d,v⟩
    rcases List.mem_cons.mp h with h|h
    · have e := congrArg Prod.fst h
      exact List.mem_cons.mpr (Or.inl e)
    · have ht := ih h
      exact List.mem_cons_of_mem _ ht

theorem routeGraph_full (G : Graph n) (seed : Fin n) (path : List (Step n)) :
    FullAtCyclic (routeGraph G seed path) G := by
  intro r p tr pos c a b ha hb e
  have cyclicSeen : ∃ z∈seed::vertices path,SameSCC G r z := by
    cases tr with
    | nil => simp at pos
    | @cons r v _ d q he tail =>
      have kept := ((routeGraph_spec G seed path d r v).mp he).2
      rcases kept with h|h
      · exact h.2
      · exact ⟨r,edge_source_seen h,same_refl r⟩
  obtain ⟨z,hz,same⟩ := cyclicSeen
  exact (routeGraph_spec G seed path c a b).mpr
    ⟨e,Or.inl ⟨same_trans (same_symm ha) hb,z,hz,same_trans (same_symm ha) same⟩⟩

/-- The precise route graph used in W1 retains the entire original trace. -/
theorem routeGraph_trace {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) :
    Trace (routeGraph G x p) x p y := by
  have lift : ∀ (s t : Fin n) (q : List (Step n)),Trace G s q t →
      (∀ e∈edges s q,e∈edges x p)→Trace (routeGraph G x p) s q t := by
    intro s t q h
    induction h with
    | nil s => intro _; exact .nil _
    | @cons s v t c q edge h ih =>
      intro sub
      have hm : (s,c,v)∈edges x p := sub _ (by simp [edges])
      exact .cons ((routeGraph_spec G x p c s v).mpr ⟨edge,Or.inr hm⟩)
        (ih (fun e he=>sub e (List.mem_cons_of_mem _ he)))
  exact lift x y p tr (fun _ he=>he)

theorem actual_route_cover {x : Fin n} {p : List (Step n)}
    {h : Fin n→Int} (hn : ReducedNonnegative (routeGraph G x p) u h) (up : Primitive u) :
    RootPeriodCover (routeGraph G x p) u h (directionBank (canonicalBank G u)*dirLen u) :=
  original_bank_route_cover (routeGraph_sub G x p) (routeGraph_full G x p) hn up

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.original_bank_route_cover
#print axioms ILR.G2Jan01.W1.routeGraph_full
#print axioms ILR.G2Jan01.W1.routeGraph_trace
#print axioms ILR.G2Jan01.W1.actual_route_cover
