import G2Jan01K2LowTax

namespace ILR.G2Jan01

open Fiber

def VectorGroupGuard (G : Graph n) (P : CircleGroup G) (target : Fiber.G) (del : List Fiber.G) : Prop :=
  (∃ pay : List Fiber.G, (∀ v∈pay, v∈selectedVectors G (fun u p=>¬P u p)) ∧ mass pay=mass del)
  ∨ (∃ a : Fiber.G, ∃ sgn : Int, (sgn=1 ∨ sgn= -1) ∧
       (∀ u p, SimpleCycle G u p → ¬P u p → 0≤normalScore a sgn (circleVector p)) ∧
       (n:Int)*len (inc a)< -normalScore a sgn target)
  ∨ (∀ u p, SimpleCycle G u p → P u p)

theorem grouped_vector_to_guard (G : Graph n) (P : CircleGroup G) (i j : Nat)
    (del : List Fiber.G) (ds : List (PaidCycle n))
    (r : paidRed ds=(parikhSum del).1) (b : paidBlue ds=(parikhSum del).2)
    (long : n<i+j) (guard : VectorGroupGuard G P (i,j) del) :
    (∃ ys : List (PaidCycle n), (∀ y∈ys, SimpleCycle G y.1 y.2.1 ∧ ¬P y.1 y.2.1) ∧
      paidRed ys=paidRed ds ∧ paidBlue ys=paidBlue ds)
    ∨ (∃ α β W : Int, 0≤W ∧ α≤W ∧ β≤W ∧ W*n<α*(i:Int)+β*(j:Int) ∧
           ∀ u p, SimpleCycle G u p → ¬P u p → weightedCircle α β p≤0) := by
  rcases guard with pay|norm|empty
  · obtain ⟨pay,mem,eq⟩ := pay
    obtain ⟨ys,data,rr,bb⟩ := paid_family_for_selected_vectors G (fun u p=>¬P u p) pay mem
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    simp only [mass,inc] at e1 e2
    exact Or.inl ⟨ys,data,by rw [rr,r]; omega,by rw [bb,b]; omega⟩
  · obtain ⟨a,sgn,unit,norm,far⟩ := norm
    let v := inc a
    let α := sgn*v.2
    let β := -(sgn*v.1)
    let W := len v
    have W0 : 0≤W := by simp [W,v,len,inc]; omega
    have aW : α≤W := by rcases unit with one|one <;> simp [α,one,W,v,len,inc] <;> omega
    have bW : β≤W := by rcases unit with one|one <;> simp [β,one,W,v,len,inc] <;> omega
    right
    refine ⟨α,β,W,W0,aW,bW,?_,?_⟩
    · simp only [normalScore,detN,height,inc,len,Int.mul_sub,Int.neg_sub,Int.mul_assoc] at far
      simp only [α,β,W,v,inc,len,Int.neg_mul,Int.mul_assoc]
      rw [Int.mul_comm ((a.1:Int)+a.2) (n:Int)]
      omega
    · intro o p cy dis
      have h := norm o p cy dis
      simp only [normalScore,detN,height,inc,circleVector,Int.mul_sub,Int.mul_assoc] at h
      simp only [weightedCircle,α,β,v,inc,Int.neg_mul,Int.mul_assoc]
      omega
  · right
    refine ⟨1,1,1,by omega,by omega,by omega,by omega,?_⟩
    intro u p cy dis
    exact False.elim (dis (empty u p cy))

/-- Assemble a true active-family target, complete original deleted family
and exact complementary guard to same original-channel isolation. -/
theorem grouped_realize_split (G : Graph n) (U : InputSupport n)
    (P : CircleGroup G) (meet : GroupIntersects G P) (otherMeet : GroupIntersects G (fun u p=>¬P u p))
    (u w : Fin n) (p : List (Step n)) (color : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (anchored : ∀ v c, SimpleCycle G v c → P v c→∃ z,z∈vertices c ∧ z∈u::vertices p)
    (old : Fiber.G) (iso : IsPoint (inputSet G U old.1 old.2) w)
    (keep del : List Fiber.G)
    (km : ∀ v∈keep, v∈selectedVectors G P)
    (dm : ∀ v∈del, v∈selectedVectors G P)
    (rel : inc old=plus (inc (totalRed color p,totalBlue color p)) (plus (mass keep) (mass del)))
    (large : n<totalRed color p+totalBlue color p+fee keep)
    (guard : VectorGroupGuard G P (totalRed color p+(parikhSum keep).1,totalBlue color p+(parikhSum keep).2) del) :
    IsPoint (inputSet G U (totalRed color p+(parikhSum keep).1) (totalBlue color p+(parikhSum keep).2)) w := by
  obtain ⟨ds,data,r,b⟩ := paid_family_for_selected_vectors G P del dm
  let i := totalRed color p+(parikhSum keep).1
  let j := totalBlue color p+(parikhSum keep).2
  have oldR : old.1=i+paidRed ds := by
    have q := congrArg Prod.fst rel
    simp only [inc,plus,mass] at q
    rw [r]
    simp only [i]
    omega
  have oldB : old.2=j+paidBlue ds := by
    have q := congrArg Prod.snd rel
    simp only [inc,plus,mass] at q
    rw [b]
    simp only [j]
    omega
  rw [oldR,oldB] at iso
  have lg : n<i+j := by simp only [i,j,fee] at large ⊢; omega
  exact grouped_isolation_preserved G U P meet otherMeet i j w ds lg data
    (actual_target_from_generators u w p color hit tr P anchored keep km) iso
    (grouped_vector_to_guard G P i j del ds r b lg guard)

end ILR.G2Jan01
#print axioms ILR.G2Jan01.grouped_realize_split
