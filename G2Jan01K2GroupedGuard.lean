import G2Jan01K2RankOne

namespace ILR.G2Jan01

open Fiber

def CircleGroup (_G : Graph n) := Fin n→List (Step n)→Prop
def GroupIntersects (G : Graph n) (P : CircleGroup G) : Prop :=
  ∀ u p v q, SimpleCycle G u p → SimpleCycle G v q → P u p → P v q → CirclesMeet p q

theorem grouped_normal_bound {G : Graph n} (P : CircleGroup G) (α β W : Int)
    (W0 : 0≤W) (rW : α≤W) (bW : β≤W)
    (norm : ∀ u p, SimpleCycle G u p → ¬P u p → weightedCircle α β p≤0)
    {u w : Fin n} (p : List (Step n)) (color : Bool)
    (h : Trace G u p w)
    (absent : ∀ o c, SimpleCycle G o c → (vertices c ⊆ vertices p) → ¬P o c) :
    weightedTrace α β color p≤W*n := by
  have all : ∀ k : Nat, ∀ p : List (Step n), p.length=k → Trace G u p w →
    (∀ o c, SimpleCycle G o c → (vertices c ⊆ vertices p) → ¬P o c) →
      weightedTrace α β color p≤W*n := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t length htrace noP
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
        have noP' : ∀ o c, SimpleCycle G o c → (vertices c ⊆ vertices rem) → ¬P o c := by
          intro o c h hc
          exact noP o c h (fun _ hz=>original _ (hc hz))
        have sub : vertices c ⊆ vertices t := by
          intro z hz
          rw [eq,vertices_append,vertices_append]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hz)))
        have hcyc := norm o c hc (noP o c hc sub)
        have smaller : rem.length<k := by
          have hcpos := hc.1
          rw [eq,List.length_append,List.length_append] at length
          rw [show rem=a++b from rfl,List.length_append]
          omega
        have remCost := ih rem.length smaller rem rfl pRem noP'
        have red : totalRed color t=totalRed color rem+redCount c := by
          rw [eq]
          simp only [totalRed,rem,redCount_append]; omega
        have blue : totalBlue color t=totalBlue color rem+blueCount c := by
          rw [eq]
          simp only [totalBlue,rem,blueCount_append]; omega
        simp only [weightedTrace,weightedCircle] at remCost hcyc ⊢
        rw [red,blue,Int.ofNat_add,Int.ofNat_add,Int.mul_add,Int.mul_add]
        omega
  exact all p.length p rfl h absent

/-- The entire removed P-family is restored as one exact batch by any
genuine opponent. An opponent having a P cycle can insert its original
instances; the other opponent either has a complementary real cycle
that pumps the same vector, or is excluded by the global normal. -/
theorem grouped_isolation_preserved (G : Graph n) (U : InputSupport n)
    (P : CircleGroup G) (pMeet : GroupIntersects G P)
    (qMeet : GroupIntersects G (fun v q=>¬P v q))
    (i j : Nat) (s : Fin n) (ds : List (PaidCycle n))
    (large : n<i+j)
    (dat : ∀ d∈ds, SimpleCycle G d.1 d.2.1 ∧ P d.1 d.2.1)
    (target : inputSet G U i j s=true)
    (old : IsPoint (inputSet G U (i+paidRed ds) (j+paidBlue ds)) s)
    (guard : (∃ ys : List (PaidCycle n), (∀ y∈ys, SimpleCycle G y.1 y.2.1 ∧ ¬P y.1 y.2.1) ∧
              paidRed ys=paidRed ds ∧ paidBlue ys=paidBlue ds)
       ∨ (∃ α β W : Int, 0≤W ∧ α≤W ∧ β≤W ∧ W*n<α*(i:Int)+β*(j:Int) ∧
           ∀ u p, SimpleCycle G u p → ¬P u p → weightedCircle α β p≤0)) :
    IsPoint (inputSet G U i j) s := by
  intro v
  by_cases same : v=s
  · subst v; simpa [single] using target
  · have no : inputSet G U (i+paidRed ds) (j+paidBlue ds) v=false := by simpa [single,same] using old v
    cases e : inputSet G U i j v
    · simp [single,same]
    · exfalso
      obtain ⟨color,u,p,hit,tr,rr,bb⟩ := (inputSet_iff_physical_trace G U i j v).mp e
      have l : n≤p.length := by have cnt := total_counts_length color p; omega
      by_cases existsP : ∃ o c, SimpleCycle G o c ∧ (vertices c ⊆ vertices p) ∧ P o c
      · obtain ⟨o,c,cy,sub,hP⟩ := existsP
        have hd : ∀ q∈ds, SimpleCycle G q.1 q.2.1 ∧ ∃ z, z∈vertices q.2.1 ∧ z∈u::vertices p := by
          intro q hq
          have d := dat q hq
          obtain ⟨z,zq,zc⟩ := pMeet q.1 q.2.1 o c d.1 cy d.2 hP
          exact ⟨d.1,z,zq,List.mem_cons_of_mem _ (sub zc)⟩
        have out := inputSet_add_paid_cycles ds hit tr hd
        rw [rr,bb,no] at out
        contradiction
      · have absent : ∀ o c, SimpleCycle G o c → (vertices c ⊆ vertices p) → ¬P o c :=
          fun o c h s pP=>existsP ⟨o,c,h,s,pP⟩
        rcases guard with ⟨qs,data,r,b⟩ | ⟨α,β,W,W0,aW,bW,high,norm⟩
        · obtain ⟨pre,c,suf,o,eq,_,hc,_⟩ := tr.extract_of_length l
          have sub : vertices c ⊆ vertices p := by
            intro z hz
            rw [eq,vertices_append,vertices_append]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hz)))
          have hQ := absent o c hc sub
          have hdat : ∀ q∈qs, SimpleCycle G q.1 q.2.1 ∧ ∃ z, z∈vertices q.2.1 ∧ z∈u::vertices p := by
            intro q hq
            have d := data q hq
            obtain ⟨z,zq,zc⟩ := qMeet q.1 q.2.1 o c d.1 hc d.2 hQ
            exact ⟨d.1,z,zq,List.mem_cons_of_mem _ (sub zc)⟩
          have out := inputSet_add_paid_cycles qs hit tr hdat
          rw [rr,bb,r,b,no] at out
          contradiction
        · have out := grouped_normal_bound P α β W W0 aW bW norm p color tr absent
          simp only [weightedTrace,rr,bb] at out
          omega

end ILR.G2Jan01
#print axioms ILR.G2Jan01.grouped_normal_bound
#print axioms ILR.G2Jan01.grouped_isolation_preserved
