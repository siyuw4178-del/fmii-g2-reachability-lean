import G2Jan01W1WeightedTemplate

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

/-- Insert a true closed walk at its actual retained vertex. The template
root sites remain available for all later generators. -/
theorem insert_closed_at_seen {x y r : Fin n} {p q : List (Step n)}
    (tr : Trace G x p y) (closed : Trace G r q r) (seen : r∈x::vertices p) :
    ∃ w,Trace G x w y ∧ w.length=p.length+q.length ∧ detWalk u w=detWalk u p+detWalk u q ∧
        ∀ z∈x::vertices p,z∈x::vertices w := by
  rcases List.mem_cons.mp seen with rfl|seen
  · refine ⟨q++p,closed.append tr,by simp; omega,by rw [detWalk_append,Int.add_comm],?_⟩
    intro z hz
    simp only [List.mem_cons,vertices_append,List.mem_append] at hz ⊢
    tauto
  · obtain ⟨a,b,eq,_,ha,hb⟩ := tr.split_at_destination seen
    refine ⟨a++q++b,(ha.append closed).append hb,?_,?_,?_⟩
    · rw [eq]
      simp only [List.length_append]
      omega
    · rw [eq]
      simp only [detWalk_append]
      omega
    · intro z hz
      rw [eq] at hz
      simp only [List.mem_cons,vertices_append,List.mem_append] at hz ⊢
      tauto

theorem canonical_loop_height_zero {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    {r : Fin n} {q : List (Step n)} (closed : Trace (zeroGraph G u) r q r) :
    detWalk u q=0 := by
  have t := subgraph_trace (canonical_sub_reduced hn) closed
  have e := zeroReduced_trace_cost t
  omega

theorem pump_generated {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y)
    (bank : List (LoopWord n)) (available : ∀ W∈bank,ActualLoop G u x p W)
    (ls : List Nat) (mem : ∀ b∈ls,b∈bank.map loopLen) :
    ∃ q,Trace G x q y ∧ q.length=p.length+ls.sum ∧ detWalk u q=detWalk u p ∧
      ∀ v∈x::vertices p,v∈x::vertices q := by
  induction ls generalizing p with
  | nil =>
    exact ⟨p,tr,by simp,rfl,fun v hv=>hv⟩
  | cons b ls ih =>
    obtain ⟨W,hW,eq⟩ := List.mem_map.mp (mem b (by simp))
    have a := available W hW
    have trW := subgraph_trace (zeroGraph_sub G u) a.1
    obtain ⟨q,hq,lq,hq0,sq⟩ := insert_closed_at_seen (u:=u) tr trW a.2.1
    have q0 := canonical_loop_height_zero hn a.1
    have availQ : ∀ V∈bank,ActualLoop G u x q V := by
      intro V hV
      have av := available V hV
      exact ⟨av.1,sq V.1 av.2.1,av.2.2⟩
    obtain ⟨z,hz,lz,z0,sz⟩ := ih hq availQ (fun v hv=>mem v (List.mem_cons_of_mem _ hv))
    refine ⟨z,hz,?_,by omega,fun v hv=>sz v (sq v hv)⟩
    simp only [List.sum_cons]
    change W.2.length=b at eq
    omega

theorem gcd_pos_of_dvd_pos {g P : Nat} (p : 0<P) (d : g∣P) : 0<g := by
  by_contra h
  have z : g=0 := by omega
  rw [z,zero_dvd_iff] at d
  omega

/-- The true fixed-height route threshold: endpoint, signed height and
ordinary length are simultaneously preserved with the same scalar bank
period. No inflated n(B+1)-state unary graph is used. -/
theorem reroute_weighted_long {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    {P : Nat} (pp : 0<P) (cover : RootPeriodCover G u h P)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y)
    (N B : Nat) (cost : (walkCost u h x y p).toNat≤B)
    (longOld : n*(B+1)+4*n*n≤p.length)
    (longNew : n*(B+1)+4*n*n≤N)
    (same : p.length%P=N%P) :
    ∃ q,Trace G x q y ∧ q.length=N ∧ detWalk u q=detWalk u p := by
  obtain ⟨T,hT⟩ := weighted_template hn cover tr
  have sb : T.base.length+1≤n*(B+1) :=
    hT.trans (Nat.mul_le_mul_left _ (by omega))
  have active : T.base.length<p.length := by omega
  let ls := T.loops.map loopLen
  let g := loopGcd T.loops
  have divP := T.period active
  have gp : 0<g := gcd_pos_of_dvd_pos pp divP
  have some : ∃ a,a∈ls := by
    cases he : ls with
    | nil =>
      have gz : g=0 := by
        change ls.foldr Nat.gcd 0=0
        rw [he]
        rfl
      omega
    | cons a as=>exact ⟨a,by simp⟩
  obtain ⟨a,am⟩ := some
  have lengthBounds : ∀ a∈ls,0<a ∧ a≤2*n := by
    intro a ha
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp ha
    exact (T.available W hW).2.2
  have sameg : p.length%g=N%g := by
    rw [←Nat.mod_mod_of_dvd p.length divP,←Nat.mod_mod_of_dvd N divP,same]
  have oldDiv : g∣p.length-T.base.length := T.congr
  obtain ⟨j,hj⟩ := oldDiv
  have oldEq : p.length=T.base.length+g*j := by omega
  have baseCong : T.base.length%g=N%g := by
    simpa [oldEq,Nat.add_mul_mod_self_left] using sameg
  have le : T.base.length≤N := by omega
  obtain ⟨k,hk⟩ := UPV2.enlargeSameResidue le baseCong
  have newDiv : g∣N-T.base.length := ⟨k,by omega⟩
  have enough : (2*n)*(2*n)≤N-T.base.length := by
    have e : (2*n)*(2*n)=4*n*n := by ring
    rw [e]
    omega
  have generated := bank_conductor am (lengthBounds a am).1
    (fun b hb=>(lengthBounds b hb).2) newDiv enough
  obtain ⟨ys,mem,s⟩ := generated
  obtain ⟨q,hq,lq,hq0,_⟩ := pump_generated hn T.actual T.loops T.available ys mem
  exact ⟨q,hq,by omega,hq0.trans T.sameHeight⟩

def HeightHit (G : Graph n) (u : Fiber.G) (x y : Fin n) (N : Nat) (v : Int) : Prop :=
  ∃ p, Trace G x p y ∧ p.length=N ∧ detWalk u p=v

/-- Exact eventual periodicity at fixed signed height, for a true weighted
route with explicit root period cover; the uniform additive threshold is
n(B+1)+4n², hence O(n⁵) for the W1 B=O(n⁴) band. -/
theorem weighted_height_stable {h : Fin n→Int}
    (hn : ReducedNonnegative G u h) {P : Nat} (pp : 0<P)
    (cover : RootPeriodCover G u h P)
    (x y : Fin n) (v : Int) (B i j : Nat)
    (bound : (v+h x-h y).toNat≤B)
    (li : n*(B+1)+4*n*n≤ i) (lj : n*(B+1)+4*n*n≤ j)
    (same : i%P=j%P) :
    HeightHit G u x y i v ↔ HeightHit G u x y j v := by
  constructor
  · rintro ⟨p,hp,len,eq⟩
    obtain ⟨q,hq,lq,he⟩ := reroute_weighted_long hn pp cover hp j B
      (by simpa [walkCost,eq] using bound) (by rwa [len]) lj (by rwa [len])
    exact ⟨q,hq,lq,he.trans eq⟩
  · rintro ⟨p,hp,len,eq⟩
    obtain ⟨q,hq,lq,he⟩ := reroute_weighted_long hn pp cover hp i B
      (by simpa [walkCost,eq] using bound) (by rwa [len]) li (by rw [len]; exact same.symm)
    exact ⟨q,hq,lq,he.trans eq⟩

/-- State-only exact band stability with the canonical true directional
period of this graph itself. A route-specific graph may instead invoke
weighted_height_stable with the original full graph's root cover. -/
theorem canonical_height_stable {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    (up : Primitive u) (positive : 0<directionBank (canonicalBank G u))
    (x y : Fin n) (v : Int) (B i j : Nat)
    (bound : (v+h x-h y).toNat≤B)
    (li : n*(B+1)+4*n*n≤ i) (lj : n*(B+1)+4*n*n≤ j)
    (same : i%(directionBank (canonicalBank G u)*dirLen u)=j%(directionBank (canonicalBank G u)*dirLen u)) :
    HeightHit G u x y i v ↔ HeightHit G u x y j v :=
  weighted_height_stable hn (Nat.mul_pos positive (dirLen_pos up)) (canonical_root_cover hn up)
    x y v B i j bound li lj same

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.weighted_height_stable
#print axioms ILR.G2Jan01.W1.reroute_weighted_long
#print axioms ILR.G2Jan01.W1.canonical_height_stable
