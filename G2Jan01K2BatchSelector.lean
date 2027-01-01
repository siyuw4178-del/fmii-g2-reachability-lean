import G2Jan01K2ComplementCertificate

namespace ILR.G2Jan01

open Fiber

def multiplyPaid (k : Nat) (cs : List (PaidCycle n)) : List (PaidCycle n) :=
  cs.map (fun c => (c.1,c.2.1,k*c.2.2))

theorem paidRed_multiply (k : Nat) (cs : List (PaidCycle n)) :
    paidRed (multiplyPaid k cs)=k*paidRed cs := by
  induction cs with
  | nil => simp [paidRed,multiplyPaid]
  | cons c cs ih =>
    change k*c.2.2*redCount c.2.1+paidRed (multiplyPaid k cs)=k*(c.2.2*redCount c.2.1+paidRed cs)
    rw [ih,Nat.mul_add,Nat.mul_assoc]

theorem paidBlue_multiply (k : Nat) (cs : List (PaidCycle n)) :
    paidBlue (multiplyPaid k cs)=k*paidBlue cs := by
  induction cs with
  | nil => simp [paidBlue,multiplyPaid]
  | cons c cs ih =>
    change k*c.2.2*blueCount c.2.1+paidBlue (multiplyPaid k cs)=k*(c.2.2*blueCount c.2.1+paidBlue cs)
    rw [ih,Nat.mul_add,Nat.mul_assoc]

/-- Quantitative exterior hypothesis used by W2b's adjacent-sector or near
direction construction; only genuine cycles in the original complement
can define the external normal. -/
def OutsideAt (G : Graph n) (Q : List (Step n)) (i j : Nat) : Prop :=
  ∀ u p (sgn : Int), SimpleCycle G u p → CircleDisjoint p Q →
    (sgn=1 ∨ sgn= -1) →
    0<sgn*detN (circleVector p) (circleVector Q) →
    (∀ v c, SimpleCycle G v c → CircleDisjoint c Q →
      sgn*detN (circleVector p) (circleVector c)≤0) →
    (n:Int)*len (inc (circleVector p))<sgn*detN (circleVector p) (i,j)

/-- Turn a literal separating determinant into an actual original graph
path-weight obstruction, with the full simple-cycle complement quantified. -/
theorem exterior_normal_guard (G : Graph n) (Q : PaidCycle n) (i j : Nat)
    (ext : ExteriorCertificate G Q.2.1 (circleVector Q.2.1))
    (outside : OutsideAt G Q.2.1 i j) : DropGuard G i j Q := by
  obtain ⟨u,p,sgn,hp,dp,unit,strict,normal⟩ := ext
  have high := outside u p sgn hp dp unit strict normal
  let v := inc (circleVector p)
  let α := -(sgn*v.2)
  let β := sgn*v.1
  let W := len v
  have v1 : 0≤v.1 := by simp [v,inc]
  have v2 : 0≤v.2 := by simp [v,inc]
  have W0 : 0≤W := by simp only [W,len]; omega
  have aW : α≤W := by
    rcases unit with h|h
    · simp [α,h,W,len]; omega
    · simp [α,h,W,len]; omega
  have bW : β≤W := by
    rcases unit with h|h
    · simp [β,h,W,len]; omega
    · simp [β,h,W,len]; omega
  right
  refine ⟨α,β,W,W0,aW,bW,?_,?_⟩
  · change (n:Int)*len v<sgn*height v (inc (i,j)) at high
    simp only [α,β,W,height,inc,Int.neg_mul,Int.mul_sub,Int.mul_assoc] at high ⊢
    rw [Int.mul_comm (len v) (n:Int)]
    omega
  · intro o t cy d
    have hh := normal o t cy d
    change sgn*height v (inc (circleVector t))≤0 at hh
    simp only [weightedCircle,α,β,height,inc,circleVector,Int.mul_sub,Int.neg_mul,Int.mul_assoc] at hh ⊢
    omega

/-- The chosen true Q has a fixed batch e≤n²(when n>0), independent of the
candidate location. Every positive or zero repetition of that batch is
a valid guarded deletion whenever the actual candidate obeys the stated
exterior height condition. Empty complements need only candidate length>n. -/
theorem actual_batch_selector (G : Graph n) (o : Fin n) (Q : List (Step n))
    (cy : SimpleCycle G o Q) :
    ∃ e : Nat, 0<e ∧ e≤n*n ∧ ∀ i j k : Nat,
      n<i+j → OutsideAt G Q i j → DropGuard G i j (o,Q,k*e) := by
  have np : 1≤n := by have q := cy.1; have b := cy.length_le; omega
  have ns : 1≤n*n := Nat.mul_pos np np
  rcases actual_complement_pump_or_exterior G Q (circleVector Q) with empty | pumps | ex
  · refine ⟨1,by omega,ns,?_⟩
    intro i j k large _
    right
    refine ⟨1,1,1,by omega,by omega,by omega,by omega,?_⟩
    intro u p hc hd
    exact False.elim (empty u p hc hd)
  · obtain ⟨e,ep,en,cs,data,r,b⟩ := pumps
    refine ⟨e,ep,en,?_⟩
    intro i j k _ _
    left
    refine ⟨multiplyPaid k cs,?_,?_,?_⟩
    · intro c h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact data d hd
    · rw [paidRed_multiply,r,circleVector,Nat.mul_assoc]
    · rw [paidBlue_multiply,b,circleVector,Nat.mul_assoc]
  · refine ⟨1,by omega,ns,?_⟩
    intro i j k _ outside
    exact exterior_normal_guard G (o,Q,k*1) i j ex outside

end ILR.G2Jan01
#print axioms ILR.G2Jan01.exterior_normal_guard
#print axioms ILR.G2Jan01.actual_batch_selector
