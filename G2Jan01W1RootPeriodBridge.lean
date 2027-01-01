import G2Jan01W1Conductor

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

theorem rootGcd_div_directionPeriod (Z : Graph n) (z : Fin n) (u : Fiber.G)
    (up : Primitive u) (all : ∀ v∈regionVectors Z (component Z z),detN u v=0) :
    rootGcd Z z ∣ directionPeriod Z (component Z z) u * dirLen u := by
  let P := fun c : Int => (rootGcd Z z:Int)∣c*(dirLen u:Int)
  have hp : P (directionPeriod Z (component Z z) u) := by
    apply same_direction_gcd_closed P
    · unfold P; simp
    · intro a b k l ha hb
      unfold P at *
      have m1 := dvd_mul_of_dvd_right ha k
      have m2 := dvd_mul_of_dvd_right hb l
      convert dvd_add m1 m2 using 1
      ring
    · intro c hc
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      obtain ⟨d,e1,e2⟩ := primitive_parallel_scale u v up (all v hv)
      have dlen : dirLen v=d*dirLen u := by simp [dirLen,e1,e2,Nat.mul_add]
      have de : dirLen v/dirLen u=d := by rw [dlen,Nat.mul_div_cancel _ (dirLen_pos up)]
      obtain ⟨x,p,⟨cy,ins⟩,eq⟩ := (regionVectors_spec _ _ _).mp hv
      have inside : SameSCC Z z x := (component_mem _ _).mp (ins x (Trace.end_in_dest cy.2.1 cy.1))
      have div := rootGcd_cycle inside cy
      have lenEq : p.length=dirLen v := by rw [eq]; exact (counts_length p).symm
      unfold P
      rw [←Int.ofNat_mul,de,←dlen,←lenEq]
      exact Int.ofNat_dvd.mpr div
  exact Int.ofNat_dvd.mp (by simpa only [P,Int.ofNat_mul] using hp)

noncomputable def zeroReducedGraph (G : Graph n) (u : Fiber.G) (h : Fin n→Int) : Graph n := by
  classical
  exact ⟨fun x y => decide (edge G true x y=true ∧ reduced u h true x y=0),
    fun x y => decide (edge G false x y=true ∧ reduced u h false x y=0)⟩

theorem zeroReduced_spec (G : Graph n) (u : Fiber.G) (h : Fin n→Int) (c : Bool) (x y : Fin n) :
    edge (zeroReducedGraph G u h) c x y=true ↔ edge G c x y=true ∧ reduced u h c x y=0 := by
  classical
  cases c <;> simp [zeroReducedGraph,edge]

theorem zeroReduced_sub (G : Graph n) (u : Fiber.G) (h : Fin n→Int) :
    Subgraph (zeroReducedGraph G u h) G := fun c x y e=>((zeroReduced_spec G u h c x y).mp e).1

theorem canonical_sub_reduced {h : Fin n→Int} (hn : ReducedNonnegative G u h) :
    Subgraph (zeroGraph G u) (zeroReducedGraph G u h) := by
  intro c x y e
  have h0 := (zeroGraph_spec G u c x y).mp e
  exact (zeroReduced_spec G u h c x y).mpr ⟨h0.1,canonical_edge_reduced_zero hn h0⟩

theorem zeroReduced_trace_cost {h : Fin n→Int} {x y : Fin n} {p : List (Step n)}
    (ht : Trace (zeroReducedGraph G u h) x p y) : detWalk u p+h x-h y=0 := by
  induction ht with
  | nil x => simp [detWalk,detN,height,inc,circleVector,redCount,blueCount]
  | @cons x z y c p edge tail ih =>
    have h0 := ((zeroReduced_spec G u h c x z).mp edge).2
    unfold reduced at h0
    have eq : detWalk u ((c,z)::p)=detWalk u [(c,z)]+detWalk u p := by
      simpa only [List.singleton_append] using detWalk_append u [(c,z)] p
    rw [eq]
    omega

theorem reduced_same_canonical {h : Fin n→Int} {x y : Fin n}
    (same : SameSCC (zeroReducedGraph G u h) x y) : SameSCC (zeroGraph G u) x y := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := same
  have e := zeroReduced_trace_cost hp
  have f := zeroReduced_trace_cost hq
  have pG := subgraph_trace (zeroReduced_sub G u h) hp
  have qG := subgraph_trace (zeroReduced_sub G u h) hq
  exact ⟨⟨p,zero_trace_of_return pG qG (by omega)⟩,
    ⟨q,zero_trace_of_return qG pG (by omega)⟩⟩

theorem reduced_canonical_same {h : Fin n→Int} (hn : ReducedNonnegative G u h) {x y : Fin n} :
    SameSCC (zeroReducedGraph G u h) x y ↔ SameSCC (zeroGraph G u) x y := by
  refine ⟨reduced_same_canonical,?_⟩
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  exact ⟨⟨p,subgraph_trace (canonical_sub_reduced hn) hp⟩,
    ⟨q,subgraph_trace (canonical_sub_reduced hn) hq⟩⟩

theorem global_oneSided {h : Fin n→Int} (hn : ReducedNonnegative G u h) (z : Fin n) :
    OneSided G u z := Or.inl (fun x p tr _ => by
      have hh := trace_reduced_nonnegative h hn tr
      omega)

theorem rootGcd_zeroBank {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    (up : Primitive u) {r x : Fin n} {p : List (Step n)}
    (same : SameSCC (zeroReducedGraph G u h) r x)
    (cyc : SimpleCycle (zeroReducedGraph G u h) x p) :
    rootGcd (zeroGraph G u) r ∣ directionBank (canonicalBank G u)*dirLen u := by
  have hsame := reduced_same_canonical same
  have eq := zeroReduced_trace_cost cyc.2.1
  have cyG := subgraph_cycle (zeroReduced_sub G u h) cyc
  have cyZ := zero_cycle_lift cyG (by omega : detWalk u p=0)
  let C : Circle (zeroGraph G u) := ⟨x,p,cyZ⟩
  have cZ : CircleRegion (component (zeroGraph G u) r) C := by
    intro v hv
    exact (component_mem _ _).mpr (same_trans hsame (circle_state_same C v hv))
  have eligible : EligibleZero G u r := ⟨global_oneSided hn _,C,cZ⟩
  obtain ⟨B,hB,_,_,fee,_⟩ := canonical_zero_cover r eligible
  have div : B.fee∣directionBank (canonicalBank G u) :=
      bankLCM_dvd (List.mem_map.mpr ⟨B,hB,rfl⟩ : B.fee∈(canonicalBank G u).map Bill.fee)
  rw [fee] at div
  have d := rootGcd_div_directionPeriod (zeroGraph G u) r u up
      (zero_component_all (global_oneSided hn r) (same_refl r))
  exact dvd_trans d (Nat.mul_dvd_mul div (dvd_refl _))

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.rootGcd_zeroBank
#print axioms ILR.G2Jan01.W1.rootGcd_div_directionPeriod
#print axioms ILR.G2Jan01.W1.reduced_canonical_same
