import G2Jan01K2SectorOffset

namespace ILR.G2Jan01

open Fiber

theorem paid_family_for_selected_vectors
    (G : Graph n) (P : Fin n→List (Step n)→Prop)
    (xs : List Fiber.G) (members : ∀ v∈xs, v∈selectedVectors G P) :
    ∃ cs : List (PaidCycle n),
      (∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ P c.1 c.2.1) ∧
      paidRed cs=(parikhSum xs).1 ∧ paidBlue cs=(parikhSum xs).2 := by
  induction xs with
  | nil => exact ⟨[],by simp,by rfl,by rfl⟩
  | cons x xs ih =>
    obtain ⟨u,p,cy,hp,eq⟩ := (selectedVectors_iff G P x).mp (members x (by simp))
    obtain ⟨cs,data,r,b⟩ := ih (fun v h=>members v (List.mem_cons_of_mem _ h))
    refine ⟨(u,p,1)::cs,?_,?_,?_⟩
    · intro c h
      rcases List.mem_cons.mp h with same | mem
      · subst c; exact ⟨cy,hp⟩
      · exact data c mem
    · change 1*redCount p+paidRed cs=x.1+(parikhSum xs).1
      rw [r,eq,circleVector,Nat.one_mul]
    · change 1*blueCount p+paidBlue cs=x.2+(parikhSum xs).2
      rw [b,eq,circleVector,Nat.one_mul]

/-- Turn any true nonnegative generator list of the original graph's fixed
reference cycle family into literal reachable support of the same channel. -/
theorem actual_target_from_generators {G : Graph n} {U : InputSupport n}
    (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (P : Fin n→List (Step n)→Prop)
    (anchored : ∀ v c, SimpleCycle G v c → P v c →
      ∃ z, z∈vertices c ∧ z∈u::vertices p)
    (xs : List Fiber.G) (members : ∀ v∈xs, v∈selectedVectors G P) :
    inputSet G U (totalRed color p+(parikhSum xs).1)
                 (totalBlue color p+(parikhSum xs).2) w=true := by
  obtain ⟨cs,data,r,b⟩ := paid_family_for_selected_vectors G P xs members
  have h : ∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧
      ∃ z, z∈vertices c.2.1 ∧ z∈u::vertices p := by
    intro d hd
    have dd := data d hd
    exact ⟨dd.1,anchored _ _ dd.1 dd.2⟩
  have out := inputSet_add_paid_cycles cs hit tr h
  rwa [r,b] at out

theorem reference_old_equation (base old new a b : Fiber.G) (k l : Nat)
    (hm : minus (inc old) (inc base)=plus (inc new) (plus (scale (k:Int) (inc a)) (scale (l:Int) (inc b)))) :
    old.1=base.1+new.1+k*a.1+l*b.1 ∧ old.2=base.2+new.2+k*a.2+l*b.2 := by
  have hr := congrArg Prod.fst hm
  have hb := congrArg Prod.snd hm
  simp only [minus,plus,scale,inc] at hr hb
  constructor
  · apply Int.ofNat_inj.mp
    simp only [Int.ofNat_add,Int.ofNat_mul]
    omega
  · apply Int.ofNat_inj.mp
    simp only [Int.ofNat_add,Int.ofNat_mul]
    omega

/-- Complete original support transfer from a true reference generator
list and two genuine guarded cycle deletion quantities. Works for any
original input color and any other original input path. -/
theorem two_trim_actual_isolation (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w : Fin n) (ref : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u ref w)
    (P : Fin n→List (Step n)→Prop)
    (anchored : ∀ v c, SimpleCycle G v c → P v c →
      ∃ z, z∈vertices c ∧ z∈u::vertices ref)
    (xs : List Fiber.G) (members : ∀ v∈xs, v∈selectedVectors G P)
    (a b : PaidCycle n) (cyA : SimpleCycle G a.1 a.2.1) (cyB : SimpleCycle G b.1 b.2.1)
    (old : Fiber.G) (oldIso : IsPoint (inputSet G U old.1 old.2) w)
    (large : n<totalRed color ref+totalBlue color ref+fee xs)
    (hm : minus (inc old) (inc (totalRed color ref,totalBlue color ref))=
        plus (mass xs) (plus (scale (a.2.2:Int) (inc (circleVector a.2.1)))
                             (scale (b.2.2:Int) (inc (circleVector b.2.1)))))
    (ga : DropGuard G (totalRed color ref+(parikhSum xs).1) (totalBlue color ref+(parikhSum xs).2) a)
    (gb : DropGuard G (totalRed color ref+(parikhSum xs).1) (totalBlue color ref+(parikhSum xs).2) b) :
    IsPoint (inputSet G U (totalRed color ref+(parikhSum xs).1) (totalBlue color ref+(parikhSum xs).2)) w := by
  obtain ⟨r,b'⟩ := reference_old_equation (totalRed color ref,totalBlue color ref) old (parikhSum xs)
    (circleVector a.2.1) (circleVector b.2.1) a.2.2 b.2.2 hm
  let i := totalRed color ref+(parikhSum xs).1
  let j := totalBlue color ref+(parikhSum xs).2
  let qs := [a,b]
  have lg : n<i+j := by simp only [i,j,fee] at large ⊢; omega
  have oldR : old.1=i+paidRed qs := by
    simp only [i,qs,paidRed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,circleVector] at r ⊢
    omega
  have oldB : old.2=j+paidBlue qs := by
    simp only [j,qs,paidBlue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,circleVector] at b' ⊢
    omega
  rw [oldR,oldB] at oldIso
  have dat : ∀ Q∈qs, SimpleCycle G Q.1 Q.2.1 ∧ DropGuard G i j Q := by
    intro Q mem
    simp only [qs,List.mem_cons,List.not_mem_nil,false_or,or_false] at mem
    rcases mem with h|h
    · subst Q; exact ⟨cyA,ga⟩
    · subst Q; exact ⟨cyB,gb⟩
  exact guarded_isolation_preserved G U pack i j w qs lg
    (actual_target_from_generators u w ref color hit tr P anchored xs members) oldIso dat

end ILR.G2Jan01
#print axioms ILR.G2Jan01.actual_target_from_generators
#print axioms ILR.G2Jan01.two_trim_actual_isolation
