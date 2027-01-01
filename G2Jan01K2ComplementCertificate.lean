import G2Jan01K2CycleEnumeration

namespace ILR.G2Jan01

open Fiber

def ComplementPumps (G : Graph n) (Q : List (Step n)) (a : Fiber.G) (e : Nat) : Prop :=
  ∃ cs : List (PaidCycle n),
      (∀ c∈cs, SimpleCycle G c.1 c.2.1 ∧ CircleDisjoint c.2.1 Q) ∧
      paidRed cs=e*a.1 ∧ paidBlue cs=e*a.2

def ExteriorCertificate (G : Graph n) (Q : List (Step n)) (a : Fiber.G) : Prop :=
  ∃ u p sgn, SimpleCycle G u p ∧ CircleDisjoint p Q ∧
    (sgn=1 ∨ sgn= (-1:Int)) ∧ 0<sgn*detN (circleVector p) a ∧
    ∀ v c, SimpleCycle G v c → CircleDisjoint c Q →
      sgn*detN (circleVector p) (circleVector c)≤0

/-- The complement of an original real circle either has no original
cycles, has a real common-cycle combination, or has an actual extreme
circle strictly separating a from *all* its original cycles. -/
theorem actual_complement_pump_or_exterior (G : Graph n) (Q : List (Step n))
    (a : Fiber.G) :
    (∀ v c, SimpleCycle G v c → ¬ CircleDisjoint c Q) ∨
      (∃ e : Nat, 0<e ∧ e≤n*n ∧ ComplementPumps G Q a e) ∨
      ExteriorCertificate G Q a := by
  let D := selectedVectors G (fun _ p=>CircleDisjoint p Q)
  let L := D.map inc
  by_cases emp : L=[]
  · left
    intro u p cy dis
    have hv : circleVector p∈D := (selectedVectors_iff G _ _).mpr ⟨u,p,cy,dis,rfl⟩
    have hv' : inc (circleVector p)∈L := List.mem_map.mpr ⟨_,hv,rfl⟩
    rw [emp] at hv'
    simp at hv'
  · have pp : ∀ v∈L, 0<len v := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      obtain ⟨u,p,cy,_,rfl⟩ := (selectedVectors_iff G _ w).mp hw
      exact cycleVector_pos cy
    obtain ⟨lo,mlo,hlo⟩ := finite_slope_min L emp pp
    obtain ⟨hi,mhi,hhi⟩ := finite_slope_max L emp pp
    obtain ⟨b,bD,rfl⟩ := List.mem_map.mp mlo
    obtain ⟨c,cD,rfl⟩ := List.mem_map.mp mhi
    obtain ⟨ub,pb,bcy,bd,rb⟩ := (selectedVectors_iff G _ b).mp bD
    obtain ⟨uc,pc,ccy,cd,rc⟩ := (selectedVectors_iff G _ c).mp cD
    have bL : inc b∈L := List.mem_map.mpr ⟨b,bD,rfl⟩
    have cL : inc c∈L := List.mem_map.mpr ⟨c,cD,rfl⟩
    have bcp : 0≤detN b c := hlo _ cL
    by_cases low : detN b a<0
    · right; right
      refine ⟨ub,pb,-1,bcy,bd,Or.inr rfl,?_,?_⟩
      · rw [←rb,Int.neg_one_mul]; omega
      · intro v p cy dis
        rw [←rb,Int.neg_one_mul]
        have mem : circleVector p∈D := (selectedVectors_iff G _ _).mpr ⟨v,p,cy,dis,rfl⟩
        have memL : inc (circleVector p)∈L := List.mem_map.mpr ⟨_,mem,rfl⟩
        have hp := hlo _ memL
        change 0≤detN b (circleVector p) at hp
        omega
    · by_cases high : detN a c<0
      · right; right
        refine ⟨uc,pc,1,ccy,cd,Or.inl rfl,?_,?_⟩
        · rw [←rc,Int.one_mul]
          have anti := height_antisymm (inc a) (inc c)
          change detN a c= -detN c a at anti
          omega
        · intro v p cy dis
          rw [←rc,Int.one_mul]
          have mem : circleVector p∈D := (selectedVectors_iff G _ _).mpr ⟨v,p,cy,dis,rfl⟩
          have memL : inc (circleVector p)∈L := List.mem_map.mpr ⟨_,mem,rfl⟩
          have hp := hhi _ memL
          change 0≤detN (circleVector p) c at hp
          have anti := height_antisymm (inc c) (inc (circleVector p))
          change detN c (circleVector p)= -detN (circleVector p) c at anti
          omega
      · right; left
        have bn : b.1+b.2≤n := rb ▸ cycleVector_le bcy
        have cn : c.1+c.2≤n := rc ▸ cycleVector_le ccy
        by_cases strict : 0<detN b c
        · obtain ⟨e,k,l,ep,en,r,b⟩ := common_two_ray_multiple a b c n strict bn cn (by omega) (by omega)
          refine ⟨e,ep,en,[(ub,pb,k),(uc,pc,l)],?_,?_,?_⟩
          · intro d h
            simp only [List.mem_cons,List.not_mem_nil,false_or,or_false] at h
            rcases h with e | e <;> subst d
            · exact ⟨bcy,bd⟩
            · exact ⟨ccy,cd⟩
          · simp only [paidRed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
            have rr := congrArg Prod.fst rb
            have rc' := congrArg Prod.fst rc
            simp only [circleVector] at rr rc'
            rw [←rr,←rc',←r]
          · simp only [paidBlue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
            have rr := congrArg Prod.snd rb
            have rc' := congrArg Prod.snd rc
            simp only [circleVector] at rr rc'
            rw [←rr,←rc',←b]
        · have bcl : height (inc b) (inc c)=0 := by change detN b c=0; omega
          have bp := pp _ bL
          have cp := pp _ cL
          have id := det_height_identity (inc b) (inc c) (inc a)
          rw [bcl,Int.zero_mul] at id
          have x : height (inc b) (inc a)≥0 := by change 0≤detN b a; omega
          have y : height (inc c) (inc a)≤0 := by
            have sy := height_antisymm (inc a) (inc c)
            change detN a c= -height (inc c) (inc a) at sy
            omega
          have eq : detN a b=0 := by
            have nz := Int.mul_nonpos_of_nonpos_of_nonneg y (show 0≤len (inc b) by omega)
            have nx := Int.le_of_mul_le_mul_right (show height (inc b) (inc a)*len (inc c)≤0*len (inc c) by rw [Int.zero_mul]; omega) cp
            have sy := height_antisymm (inc a) (inc b)
            change detN a b= -height (inc b) (inc a) at sy
            omega
          have bpos := bcy.1
          have lenB := counts_length pb
          have ppB : 0<b.1+b.2 := by rw [rb]; simp only [circleVector]; omega
          obtain ⟨e,k,ep,en,r,b⟩ := common_parallel_multiple a b n ppB bn eq
          have np : 1≤n := by omega
          have ns : n≤n*n := by
            have z := Nat.mul_le_mul_left n np
            simpa using z
          refine ⟨e,ep,by omega,[(ub,pb,k)],?_,?_,?_⟩
          · intro d h
            have eq : d=(ub,pb,k) := by simpa using h
            subst d
            exact ⟨bcy,bd⟩
          · simp only [paidRed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
            have rr := congrArg Prod.fst rb
            simp only [circleVector] at rr
            rw [←rr,←r]
          · simp only [paidBlue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
            have rr := congrArg Prod.snd rb
            simp only [circleVector] at rr
            rw [←rr,←b]

end ILR.G2Jan01
#print axioms ILR.G2Jan01.actual_complement_pump_or_exterior
