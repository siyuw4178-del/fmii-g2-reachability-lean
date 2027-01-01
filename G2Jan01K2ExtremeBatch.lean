import G2Jan01K2ParallelActual

namespace ILR.G2Jan01

open Fiber

/-- For a genuine globally extreme circle, the common batch can be taken
e≤n, not merely n²: either another exact parallel real circle supplies
the batch, or the original complement lies strictly on one side. -/
theorem actual_extreme_batch_selector (G : Graph n) (o : Fin n) (Q : List (Step n))
    (cy : SimpleCycle G o Q)
    (oneSide : ∀ v p, SimpleCycle G v p → 0≤detN (circleVector Q) (circleVector p)) :
    ∃ e : Nat, 0<e ∧ e≤n ∧ ∀ i j k : Nat,
      n<i+j → OutsideAt G Q i j → DropGuard G i j (o,Q,k*e) := by
  let a := circleVector Q
  have np : 1≤n := by have b := cy.length_le; have c := cy.1; omega
  by_cases parallel : ∃ v p, SimpleCycle G v p ∧ CircleDisjoint p Q ∧ detN a (circleVector p)=0
  · obtain ⟨v,p,h,dis,par⟩ := parallel
    have pp : 0<(circleVector p).1+(circleVector p).2 := by have t:=h.1; simp [circleVector,counts_length]; omega
    obtain ⟨e,k,ep,en,r,b⟩ := common_parallel_multiple a (circleVector p) n pp (cycleVector_le h) par
    refine ⟨e,ep,en,?_⟩
    intro i j l _ _
    left
    refine ⟨[(v,p,l*k)],?_,?_,?_⟩
    · intro c h'
      have eq : c=(v,p,l*k) := by simpa using h'
      subst c
      exact ⟨h,dis⟩
    · change l*k*redCount p+0=l*e*redCount Q
      rw [Nat.add_zero,Nat.mul_assoc,Nat.mul_assoc]
      change e*redCount Q=k*redCount p at r
      rw [r]
    · change l*k*blueCount p+0=l*e*blueCount Q
      rw [Nat.add_zero,Nat.mul_assoc,Nat.mul_assoc]
      change e*blueCount Q=k*blueCount p at b
      rw [b]
  · let D := selectedVectors G (fun _ p=>CircleDisjoint p Q)
    let L := D.map inc
    by_cases emp : L=[]
    · refine ⟨1,by omega,np,?_⟩
      intro i j k large _
      right
      refine ⟨1,1,1,by omega,by omega,by omega,by omega,?_⟩
      intro v p h dis
      have mem : circleVector p∈D := (selectedVectors_iff G _ _).mpr ⟨v,p,h,dis,rfl⟩
      have ml : inc (circleVector p)∈L := List.mem_map.mpr ⟨_,mem,rfl⟩
      rw [emp] at ml
      simp at ml
    · have pp : ∀ x∈L, 0<len x := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
        obtain ⟨u,p,cy,_,rfl⟩ := (selectedVectors_iff G _ v).mp hv
        exact cycleVector_pos cy
      obtain ⟨v,hv,hbot⟩ := finite_slope_min L emp pp
      obtain ⟨c,cd,rfl⟩ := List.mem_map.mp hv
      obtain ⟨u,p,h,dis,rfl⟩ := (selectedVectors_iff G _ c).mp cd
      have side := oneSide u p h
      have strict : 0<detN a (circleVector p) := by
        have neq : detN a (circleVector p)≠0 := fun q => parallel ⟨u,p,h,dis,q⟩
        change 0≤detN a (circleVector p) at side
        omega
      have ext : ExteriorCertificate G Q a := by
        refine ⟨u,p,-1,h,dis,Or.inr rfl,?_,?_⟩
        · change 0<(-1:Int)*detN (circleVector p) a
          rw [Int.neg_one_mul]
          have anti := height_antisymm (inc a) (inc (circleVector p))
          change detN a (circleVector p)= -detN (circleVector p) a at anti
          omega
        · intro w t h' dis'
          have md : circleVector t∈D := (selectedVectors_iff G _ _).mpr ⟨w,t,h',dis',rfl⟩
          have ml : inc (circleVector t)∈L := List.mem_map.mpr ⟨_,md,rfl⟩
          have pp := hbot _ ml
          change 0≤detN (circleVector p) (circleVector t) at pp
          rw [Int.neg_one_mul]
          omega
      refine ⟨1,by omega,np,?_⟩
      intro i j k _ outside
      exact exterior_normal_guard G (o,Q,k*1) i j ext outside

end ILR.G2Jan01
#print axioms ILR.G2Jan01.actual_extreme_batch_selector
