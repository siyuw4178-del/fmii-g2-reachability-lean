import G2Jan01W1ZeroTemplate

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fiber.G}

theorem loopGcd_append_left (A B : List (LoopWord n)) : loopGcd (A++B)∣loopGcd A := by
  apply dvd_gcd_of_all
  intro a ha
  apply gcd_dvd_mem
  rw [List.map_append]
  exact List.mem_append_left _ ha

theorem loopGcd_append_right (A B : List (LoopWord n)) : loopGcd (A++B)∣loopGcd B := by
  apply dvd_gcd_of_all
  intro a ha
  apply gcd_dvd_mem
  rw [List.map_append]
  exact List.mem_append_right _ ha

/-- Actual concatenation preserves every positive crossing edge, restores
the exact old two-coordinate height, and embeds all short zero loop
generators from both reference paths at their original state sites. -/
theorem combine_template {P : Nat} {x z v y : Fin n} {a b : List (Step n)} {c : Bool}
    (T : Template G u x z a P) (S : Template G u v y b P) (e : edge G c z v=true) :
    ∃ R : Template G u x y (a++[(c,v)]++b) P,
      R.base.length+1=(T.base.length+1)+(S.base.length+1) := by
  let base := T.base++[(c,v)]++S.base
  let loops := T.loops++S.loops
  have tr : Trace G x base y := (T.actual.append (Trace.cons e (.nil _))).append S.actual
  have h : detWalk u base=detWalk u (a++[(c,v)]++b) := by
    simp only [base,detWalk_append,T.sameHeight,S.sameHeight]
  have le : base.length≤(a++[(c,v)]++b).length := by
    simp only [base,List.length_append,List.length_cons,List.length_nil]
    have l1 := T.leOld
    have l2 := S.leOld
    omega
  have av : ∀ W∈loops,ActualLoop G u x base W := by
    intro W hw
    rcases List.mem_append.mp hw with hw|hw
    · have h := T.available W hw
      refine ⟨h.1,?_,h.2.2⟩
      simp only [base,vertices_append,List.mem_cons,List.mem_append] at h ⊢
      rcases List.mem_cons.mp h.2.1 with ht|ht
      · exact Or.inl ht
      · exact Or.inr (Or.inl (Or.inl ht))
    · have h := S.available W hw
      refine ⟨h.1,?_,h.2.2⟩
      rcases List.mem_cons.mp h.2.1 with r|r
      · simp only [base,vertices_append,List.mem_cons,List.mem_append,vertices]
        simp [r]
      · simp only [base,vertices_append,List.mem_cons,List.mem_append]
        exact Or.inr (Or.inr r)
  have eq : (a++[(c,v)]++b).length-base.length=
       (a.length-T.base.length)+(b.length-S.base.length) := by
    simp only [base,List.length_append,List.length_cons,List.length_nil]
    have l1 := T.leOld
    have l2 := S.leOld
    omega
  have dA := loopGcd_append_left T.loops S.loops
  have dB := loopGcd_append_right T.loops S.loops
  have cong : loopGcd loops∣(a++[(c,v)]++b).length-base.length := by
    rw [eq]
    exact dvd_add (dvd_trans dA T.congr) (dvd_trans dB S.congr)
  have per : base.length<(a++[(c,v)]++b).length→loopGcd loops∣P := by
    intro long
    have atLeast : T.base.length<a.length ∨ S.base.length<b.length := by
      have l1 := T.leOld
      have l2 := S.leOld
      simp only [base,List.length_append,List.length_cons,List.length_nil] at long
      omega
    rcases atLeast with h|h
    · exact dvd_trans dA (T.period h)
    · exact dvd_trans dB (S.period h)
  let R : Template G u x y (a++[(c,v)]++b) P :=
    ⟨base,loops,tr,h,le,av,cong,per⟩
  exact ⟨R,by simp [R,base]; omega⟩

def walkCost (u : Fiber.G) (h : Fin n→Int) (x y : Fin n) (p : List (Step n)) : Int :=
    detWalk u p+h x-h y

theorem split_first_positive {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) :
    Trace (zeroReducedGraph G u h) x p y ∨
      ∃ a b z v c, p=a++[(c,v)]++b ∧
        Trace (zeroReducedGraph G u h) x a z ∧
        edge G c z v=true ∧ 0<reduced u h c z v ∧ Trace G v b y := by
  induction tr with
  | nil x => exact Or.inl (.nil _)
  | @cons x z y c p e tail ih =>
    have nn := hn c x z e
    by_cases h0 : reduced u h c x z=0
    · have ez := (zeroReduced_spec G u h c x z).mpr ⟨e,h0⟩
      rcases ih with h|⟨a,b,v,w,d,eq,ha,he,hp,hb⟩
      · exact Or.inl (.cons ez h)
      · refine Or.inr ⟨(c,z)::a,b,v,w,d,?_,.cons ez ha,he,hp,hb⟩
        simp [eq]
    · exact Or.inr ⟨[],p,x,z,c,rfl,.nil _,e,by omega,tail⟩

/-- True weighted route compression: each positive edge is retained,
each zero stretch contributes one simple actual reference, and all
remaining zero-loop generators are pooled into a single gcd bank.
The state-only reference length is at most n*(B+1)-1, where B is
the actual nonnegative reduced weight (no layer enlargement). -/
theorem weighted_template {h : Fin n→Int} (hn : ReducedNonnegative G u h)
    {P : Nat} (cover : RootPeriodCover G u h P)
    {x y : Fin n} {p : List (Step n)} (tr : Trace G x p y) :
    ∃ T : Template G u x y p P,
      T.base.length+1≤n*((walkCost u h x y p).toNat+1) := by
  have all : ∀ m (x y : Fin n) (p : List (Step n)),p.length=m→Trace G x p y →
    ∃ T : Template G u x y p P,T.base.length+1≤n*((walkCost u h x y p).toNat+1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x y p eq tr
      rcases split_first_positive hn tr with zero|⟨a,b,z,v,c,he,ha,ed,pos,hb⟩
      · obtain ⟨T,hT⟩ := zero_stretch_template cover zero
        have eq0 := zeroReduced_trace_cost zero
        refine ⟨T,?_⟩
        simpa [walkCost,eq0] using hT
      · obtain ⟨T,hT⟩ := zero_stretch_template cover ha
        have sml : b.length<m := by
          rw [he] at eq
          simp only [List.length_append,List.length_cons,List.length_nil] at eq
          omega
        obtain ⟨S,hS⟩ := ih b.length sml v y b rfl hb
        obtain ⟨R,hR⟩ := combine_template T S ed
        have ha0 := zeroReduced_trace_cost ha
        have hbpos := trace_reduced_nonnegative h hn hb
        have pcost := trace_reduced_nonnegative h hn tr
        have costs : walkCost u h x y p=walkCost u h v y b+reduced u h c z v := by
          rw [he]
          simp only [walkCost,detWalk_append,reduced]
          omega
        have con : (walkCost u h v y b).toNat+1≤(walkCost u h x y p).toNat := by
          have zn := Int.toNat_of_nonneg (show 0≤walkCost u h v y b from hbpos)
          have zp := Int.toNat_of_nonneg (show 0≤walkCost u h x y p from pcost)
          omega
        have Rsize : R.base.length+1≤n+n*((walkCost u h v y b).toNat+1) := by omega
        have nle := Nat.mul_le_mul_left n con
        have goalLe : R.base.length+1≤n*((walkCost u h x y p).toNat+1) := by
          rw [Nat.mul_add,Nat.mul_one]
          omega
        subst p
        exact ⟨R,goalLe⟩
  exact all p.length x y p rfl tr

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.weighted_template
#print axioms ILR.G2Jan01.W1.combine_template
#print axioms ILR.G2Jan01.W1.split_first_positive
