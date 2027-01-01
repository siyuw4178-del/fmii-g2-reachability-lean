import G2Jan01W1FinalUpper

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

def FeedbackBound (G : Graph n) (k : Nat) : Prop :=
  ∃ S : Finset (Fin n),S.card≤k ∧
    ∀ x p,SimpleCycle G x p→∃ z∈S,z∈vertices p

theorem feedback_deleted_acyclic (G : Graph n) (k : Nat) (S : Finset (Fin n))
    (size : S.card≤k)
    (acyclic : ∀ x p,Trace G x p x→0<p.length→(∀ z∈x::vertices p,z∉S)→False) :
    FeedbackBound G k := by
  classical
  refine ⟨S,size,?_⟩
  intro x p cyc
  by_contra! no
  have av : ∀ z∈x::vertices p,z∉S := by
    intro z hz hs
    rcases List.mem_cons.mp hz with rfl|hz
    · exact no _ hs (Trace.end_in_dest cyc.2.1 cyc.1)
    · exact no z hs hz
  exact acyclic x p cyc.2.1 cyc.1 av

theorem feedback_packing (G : Graph n) (k : Nat) (feedback : FeedbackBound G k) :
    PackingBound G k := by
  obtain ⟨S,size,h⟩ := feedback
  intro cs pair
  have all : ∃ vs : List (Fin n),vs.length=cs.length∧vs.Nodup∧
    (∀ v∈vs,v∈S) ∧ ∀ v∈vs,∃ C∈cs,v∈vertices C.trace := by
      induction cs with
      | nil=>exact ⟨[],rfl,by simp,by simp,by simp⟩
      | cons C cs ih =>
        obtain ⟨hd,ht⟩ := List.pairwise_cons.mp pair
        obtain ⟨vs,l,nd,sub,mem⟩ := ih ht
        obtain ⟨z,hz,hC⟩ := h C.root C.trace C.simple
        have noz : z∉vs := by
          intro v
          obtain ⟨D,hD,hd'⟩ := mem z v
          exact hd D hD ⟨z,hC,hd'⟩
        refine ⟨z::vs,by simp [l],List.nodup_cons.mpr ⟨noz,nd⟩,?_,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hz
          · exact sub v hv
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact ⟨C,by simp,hC⟩
          · obtain ⟨D,hD,hv⟩ := mem v hv
            exact ⟨D,List.mem_cons_of_mem _ hD,hv⟩
  obtain ⟨vs,len,nd,sub,_⟩ := all
  have a := noDup_card_region nd sub
  rw [len] at a
  exact a.trans size

/-- Explicit original integer cap for the W1 finite real bound. -/
noncomputable def classA_cap (n k : Nat) : Nat :=
  Nat.ceil (18*(n:ℝ)^5+2*uniformBound n k)

theorem classA_cap_positive (n k : Nat) (np : 0<n) : 0<classA_cap n k := by
  apply Nat.ceil_pos.mpr
  have h1 : 0<18*(n:ℝ)^5 := mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr np) _)
  have h2 : 0≤2*uniformBound n k := mul_nonneg (by norm_num) (uniform_nonneg n k)
  exact add_pos_of_pos_of_nonneg h1 h2

theorem classA_point_upper (G : Graph n) (A : ClassA G) (k : Nat) (pack : PackingBound G k)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (U : InputSupport n) (i j : Nat) (s : Fin n) (hit : IsPoint (inputSet G U i j) s) :
    ∃ a b : Nat, 0<a+b ∧ ((a+b:Nat):ℝ)≤18*(n:ℝ)^5+2*uniformBound n k ∧
      IsPoint (inputSet G U a b) s := by
  let p : Fiber.G := (i,j)
  have h : inputSet G U p.1 p.2 s=true := by
    change inputSet G U i j s=true
    rw [hit s]
    simp [single]
  obtain ⟨q,qa,qb,bound,support⟩ := classA_support_upper G A k pack subcritical p ⟨U,s,h⟩
  have iso : IsPoint (inputSet G U q.1 q.2) s := by
    intro v
    rw [support U v]
    exact hit v
  have pos : 0<q.1+q.2 := by
    by_contra neg
    have z1 : q.1=0 := by omega
    have z2 : q.2=0 := by omega
    have e := iso s
    rw [z1,z2] at e
    simp [inputSet,empty,single] at e
  exact ⟨q.1,q.2,pos,bound,iso⟩

/-- Original FM-II Boolean support semantics, all states and all original
input channels, same state budget and explicit uniform subcritical cap. -/
theorem classA_locally_reachable_upper (G : Graph n) (A : ClassA G) (k : Nat)
    (pack : PackingBound G k) (np : 0<n)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (U : Inputs n m) (lr : LocallyReachable G U) :
    IsReachableIn G U (classA_cap n k) := by
  obtain ⟨N,h⟩ := lr
  refine ⟨classA_cap_positive n k np,?_⟩
  intro s
  obtain ⟨r,i,j,_,_,iso⟩ := h.2 s
  obtain ⟨a,b,pos,bound,iso'⟩ := classA_point_upper G A k pack subcritical (U r) i.val j.val s iso
  have le : a+b≤classA_cap n k := by
    have ceil := Nat.le_ceil (18*(n:ℝ)^5+2*uniformBound n k)
    exact Nat.cast_le.mp (bound.trans ceil)
  exact ⟨r,⟨a,by omega⟩,⟨b,by omega⟩,pos,le,iso'⟩

theorem classA_fvs_locally_reachable_upper (G : Graph n) (A : ClassA G) (k : Nat)
    (feedback : FeedbackBound G k) (np : 0<n)
    (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (U : Inputs n m) (lr : LocallyReachable G U) :
    IsReachableIn G U (classA_cap n k) :=
  classA_locally_reachable_upper G A k (feedback_packing G k feedback) np subcritical U lr

theorem classA_deleted_acyclic_upper (G : Graph n) (A : ClassA G) (k : Nat)
    (S : Finset (Fin n)) (size : S.card≤k)
    (acyclic : ∀ x p,Trace G x p x→0<p.length→(∀ z∈x::vertices p,z∉S)→False)
    (np : 0<n) (subcritical : ((2*k-1:Nat):ℝ)≤2*(n:ℝ)/Real.exp 1)
    (U : Inputs n m) (lr : LocallyReachable G U) :
    IsReachableIn G U (classA_cap n k) :=
  classA_fvs_locally_reachable_upper G A k (feedback_deleted_acyclic G k S size acyclic) np subcritical U lr

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.classA_point_upper
#print axioms ILR.G2Jan01.W1.classA_locally_reachable_upper
#print axioms ILR.G2Jan01.W1.classA_fvs_locally_reachable_upper
#print axioms ILR.G2Jan01.W1.classA_deleted_acyclic_upper
#print axioms ILR.G2Jan01.W1.feedback_packing
