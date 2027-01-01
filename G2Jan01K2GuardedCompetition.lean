import G2Jan01K2TruePumping

/-! W2b's full *original graph* competition mechanism for ν≤2. The deleted
circle Q is a genuine original simple cycle; every quantifier about the
complement ranges over all real original cycles, not merely the target's
visited edges. -/
namespace ILR.G2Jan01

def CirclesMeet (p q : List (Step n)) : Prop :=
  ∃ z, z∈vertices p ∧ z∈vertices q

def PackingAtMostTwo (G : Graph n) : Prop :=
  ∀ u v w : Fin n, ∀ p q r : List (Step n),
    SimpleCycle G u p → SimpleCycle G v q → SimpleCycle G w r →
    CirclesMeet p q ∨ CirclesMeet p r ∨ CirclesMeet q r

def TraceAvoids (u : Fin n) (p q : List (Step n)) : Prop :=
  ∀ z, z∈u::vertices p → z∉vertices q

def CircleDisjoint (p q : List (Step n)) : Prop :=
  ∀ z, z∈vertices p → z∉vertices q

theorem complement_cycles_meet {G : Graph n} {o u v : Fin n}
    {Q p q : List (Step n)} (pack : PackingAtMostTwo G)
    (hQ : SimpleCycle G o Q) (hp : SimpleCycle G u p) (hq : SimpleCycle G v q)
    (ap : CircleDisjoint p Q) (aq : CircleDisjoint q Q) :
    CirclesMeet p q := by
  rcases pack o u v Q p q hQ hp hq with a | a | done
  · obtain ⟨z,zQ,zP⟩ := a
    exact False.elim (ap z zP zQ)
  · obtain ⟨z,zQ,zq⟩ := a
    exact False.elim (aq z zq zQ)
  · exact done

theorem long_avoiding_cycle {G : Graph n} {u w : Fin n} {p Q : List (Step n)}
    (h : Trace G u p w) (large : n≤p.length) (avoid : TraceAvoids u p Q) :
    ∃ c : Fin n, ∃ r : List (Step n), SimpleCycle G c r ∧
      CircleDisjoint r Q ∧ (vertices r ⊆ vertices p) := by
  obtain ⟨pre,cyc,suf,o,eq,_,hc,_⟩ := h.extract_of_length large
  have sub : vertices cyc ⊆ vertices p := by
    intro z hz
    rw [eq,vertices_append,vertices_append]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hz)))
  exact ⟨o,cyc,hc,fun z hz => avoid z (List.mem_cons_of_mem _ (sub hz)),sub⟩

/-- Every designated complement cycle has a common real visited vertex
with any long opponent that avoids Q. All original input possibilities
are allowed in the opponent trace. -/
theorem avoiding_family_intersects {G : Graph n} {u w o : Fin n}
    {p Q : List (Step n)} (pack : PackingAtMostTwo G)
    (h : Trace G u p w) (large : n≤p.length) (avoid : TraceAvoids u p Q)
    (hQ : SimpleCycle G o Q) (cs : List (PaidCycle n))
    (data : ∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ CircleDisjoint c.2.1 Q) :
    ∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧
        ∃ z, z∈vertices c.2.1 ∧ z∈u::vertices p := by
  obtain ⟨v,q,hq,dq,sub⟩ := long_avoiding_cycle h large avoid
  intro c mem
  obtain ⟨hc,dc⟩ := data c mem
  obtain ⟨z,zc,zq⟩ := complement_cycles_meet pack hQ hc hq dc dq
  exact ⟨hc,z,zc,List.mem_cons_of_mem _ (sub zq)⟩

def weightedTrace (α β : Int) (color : Bool) (p : List (Step n)) : Int :=
  α*(totalRed color p:Int)+β*(totalBlue color p:Int)
def weightedCircle (α β : Int) (p : List (Step n)) : Int :=
  α*(redCount p:Int)+β*(blueCount p:Int)

/-- Exact complement external-normal certificate. If all actual simple
cycles of G−V(Q) have nonpositive weight, every actual G−V(Q) input path
has weight ≤nW even when it uses any edges absent from the original target. -/
theorem avoiding_trace_normal_bound {G : Graph n} (α β W : Int)
    (W0 : 0≤W) (rW : α≤W) (bW : β≤W) (Q : List (Step n))
    (normal : ∀ o p, SimpleCycle G o p → CircleDisjoint p Q →
       weightedCircle α β p≤0)
    {u w : Fin n} (p : List (Step n)) (color : Bool)
    (h : Trace G u p w) (avoid : TraceAvoids u p Q) :
    weightedTrace α β color p≤W*n := by
  have all : ∀ k : Nat, ∀ p : List (Step n), p.length=k → Trace G u p w →
        TraceAvoids u p Q → weightedTrace α β color p≤W*n := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t length htrace noQ
      by_cases nd : (u::vertices t).Nodup
      · have count := nodup_length_le_fin nd
        rw [List.length_cons,vertices_length] at count
        have counts := total_counts_length color t
        have r0 : 0≤(totalRed color t:Int) := by omega
        have b0 : 0≤(totalBlue color t:Int) := by omega
        have x := Int.mul_le_mul_of_nonneg_right rW r0
        have y := Int.mul_le_mul_of_nonneg_right bW b0
        have tot : (totalRed color t:Int)+(totalBlue color t:Int)≤(n:Int) := by omega
        have full := Int.mul_le_mul_of_nonneg_left tot W0
        rw [Int.mul_add] at full
        unfold weightedTrace
        omega
      · obtain ⟨a,c,b,o,eq,pre,hc,suf⟩ := htrace.extract_simple_cycle nd
        let rem := a++b
        have pRem : Trace G u rem w := pre.append suf
        have original : ∀ z, z∈vertices rem → z∈vertices t := by
          intro z hz
          rw [show rem=a++b from rfl,vertices_append] at hz
          rw [eq,vertices_append,vertices_append]
          rcases List.mem_append.mp hz with aP | bP
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl aP)))
          · exact List.mem_append.mpr (Or.inr bP)
        have keep : TraceAvoids u rem Q := by
          intro z hz
          apply noQ z
          rcases List.mem_cons.mp hz with r | t
          · exact List.mem_cons.mpr (Or.inl r)
          · exact List.mem_cons_of_mem _ (original z t)
        have dcyc : CircleDisjoint c Q := by
          intro z hz
          apply noQ z
          apply List.mem_cons_of_mem
          rw [eq,vertices_append,vertices_append]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hz)))
        have hcyc := normal o c hc dcyc
        have smaller : rem.length<k := by
          have hcpos := hc.1
          rw [eq,List.length_append,List.length_append] at length
          rw [show rem=a++b from rfl,List.length_append]
          omega
        have remCost := ih rem.length smaller rem rfl pRem keep
        have red : totalRed color t=totalRed color rem+redCount c := by
          rw [eq]
          simp only [totalRed,rem,redCount_append]; omega
        have blue : totalBlue color t=totalBlue color rem+blueCount c := by
          rw [eq]
          simp only [totalBlue,rem,blueCount_append]; omega
        simp only [weightedTrace,weightedCircle] at remCost hcyc ⊢
        rw [red,blue,Int.ofNat_add,Int.ofNat_add,Int.mul_add,Int.mul_add]
        omega
  exact all p.length p rfl h avoid

/-- Either an exact paid nonnegative replacement from real complement
cycles is available, or an actual global external normal excludes every
avoiding path. These are the two distinct W2b cases. -/
def DropGuard (G : Graph n) (i j : Nat) (Q : PaidCycle n) : Prop :=
  (∃ cs : List (PaidCycle n),
      (∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ CircleDisjoint c.2.1 Q.2.1) ∧
      paidRed cs=Q.2.2*redCount Q.2.1 ∧ paidBlue cs=Q.2.2*blueCount Q.2.1)
  ∨ (∃ α β W : Int, 0≤W ∧ α≤W ∧ β≤W ∧ W*n<α*(i:Int)+β*(j:Int) ∧
       ∀ v p, SimpleCycle G v p → CircleDisjoint p Q.2.1 → weightedCircle α β p≤0)

/-- Resolve the drop against one original physical opponent path. The
chosen reinsertion cycles all meet that *same* path, allowing later
independent choices to be combined without loss of visited vertices. -/
theorem guarded_drop_witness {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (pack : PackingAtMostTwo G) (color : Bool) (h : Trace G u p w)
    (large : n<totalRed color p+totalBlue color p)
    (Q : PaidCycle n) (hQ : SimpleCycle G Q.1 Q.2.1)
    (guard : DropGuard G (totalRed color p) (totalBlue color p) Q) :
    ∃ cs : List (PaidCycle n),
      (∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ ∃ z, z∈vertices c.2.1 ∧ z∈u::vertices p) ∧
       paidRed cs=Q.2.2*redCount Q.2.1 ∧ paidBlue cs=Q.2.2*blueCount Q.2.1 := by
  by_cases meet : ∃ z, z∈vertices Q.2.1 ∧ z∈u::vertices p
  · refine ⟨[Q],?_,by simp [paidRed],by simp [paidBlue]⟩
    intro c mem
    have e : c=Q := by simpa using mem
    subst c
    exact ⟨hQ,meet⟩
  · have avoid : TraceAvoids u p Q.2.1 := fun z hz hq => meet ⟨z,hq,hz⟩
    rcases guard with ⟨cs,data,r,b⟩ | ⟨α,β,W,W0,αW,βW,high,norm⟩
    · have counts := total_counts_length color p
      have long : n≤p.length := by omega
      exact ⟨cs,avoiding_family_intersects pack h long avoid hQ cs data,r,b⟩
    · have fence := avoiding_trace_normal_bound α β W W0 αW βW Q.2.1 norm p color h avoid
      unfold weightedTrace at fence
      omega

private theorem paidRed_append (as bs : List (PaidCycle n)) :
    paidRed (as++bs)=paidRed as+paidRed bs := by
  induction as with
  | nil => simp [paidRed]
  | cons a as ih => simp only [paidRed,List.map_cons,List.sum_cons,List.cons_append] at ih ⊢; omega
private theorem paidBlue_append (as bs : List (PaidCycle n)) :
    paidBlue (as++bs)=paidBlue as+paidBlue bs := by
  induction as with
  | nil => simp [paidBlue]
  | cons a as ih => simp only [paidBlue,List.map_cons,List.sum_cons,List.cons_append] at ih ⊢; omega

/-- All guarded increments are simultaneously realized in one real trace,
even when different complement cases were resolved independently. -/
theorem guarded_family_witness {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (pack : PackingAtMostTwo G) (color : Bool) (h : Trace G u p w)
    (large : n<totalRed color p+totalBlue color p) (Qs : List (PaidCycle n))
    (data : ∀ Q∈Qs, SimpleCycle G Q.1 Q.2.1 ∧
      DropGuard G (totalRed color p) (totalBlue color p) Q) :
    ∃ cs : List (PaidCycle n),
      (∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ ∃ z, z∈vertices c.2.1 ∧ z∈u::vertices p) ∧
      paidRed cs=paidRed Qs ∧ paidBlue cs=paidBlue Qs := by
  induction Qs with
  | nil => exact ⟨[],by intro c h; simp at h,rfl,rfl⟩
  | cons Q Qs ih =>
    obtain ⟨hQ,guard⟩ := data Q (by simp)
    obtain ⟨one,oneD,oneR,oneB⟩ := guarded_drop_witness pack color h large Q hQ guard
    obtain ⟨rest,restD,restR,restB⟩ := ih (fun Q h => data Q (List.mem_cons_of_mem _ h))
    refine ⟨one++rest,?_,?_,?_⟩
    · intro c mem
      rcases List.mem_append.mp mem with h | h
      · exact oneD c h
      · exact restD c h
    · rw [paidRed_append,oneR,restR]; rfl
    · rw [paidBlue_append,oneB,restB]; rfl

/-- Full original-input/support competition transfer for the W2b compression:
whenever a new real target witness and the concrete guarded increments
have been constructed, no competing endpoint reachable by any input
color of the same channel can survive. -/
theorem guarded_isolation_preserved (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (i j : Nat) (s : Fin n) (Qs : List (PaidCycle n))
    (large : n<i+j)
    (target : inputSet G U i j s=true)
    (old : IsPoint (inputSet G U (i+paidRed Qs) (j+paidBlue Qs)) s)
    (data : ∀ Q∈Qs, SimpleCycle G Q.1 Q.2.1 ∧ DropGuard G i j Q) :
    IsPoint (inputSet G U i j) s := by
  intro v
  by_cases same : v=s
  · subst v
    simpa [single] using target
  · have absent : inputSet G U (i+paidRed Qs) (j+paidBlue Qs) v=false := by
      simpa [single,same] using old v
    cases e : inputSet G U i j v
    · simp [single,same]
    · exfalso
      obtain ⟨c,u,p,hit,hp,rr,bb⟩ := (inputSet_iff_physical_trace G U i j v).mp e
      have l : n<totalRed c p+totalBlue c p := by omega
      have hdata : ∀ Q∈Qs, SimpleCycle G Q.1 Q.2.1 ∧
          DropGuard G (totalRed c p) (totalBlue c p) Q := by simpa [rr,bb] using data
      obtain ⟨cs,csD,csR,csB⟩ := guarded_family_witness pack c hp l Qs hdata
      have new := inputSet_add_paid_cycles cs hit hp csD
      rw [rr,bb,csR,csB] at new
      simp [absent] at new

end ILR.G2Jan01

#print axioms ILR.G2Jan01.complement_cycles_meet
#print axioms ILR.G2Jan01.avoiding_family_intersects
#print axioms ILR.G2Jan01.avoiding_trace_normal_bound
#print axioms ILR.G2Jan01.guarded_isolation_preserved
