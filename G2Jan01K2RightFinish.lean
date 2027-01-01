import G2Jan01K2SmallSectorFinish

namespace ILR.G2Jan01

open Fiber

theorem swap_old_ref_height (p ref : List (Step n)) (color rc : Bool) (a : Fiber.G) :
    height (inc (swappedVector a))
      (minus (inc (totalRed (!color) (swappedTrace p),totalBlue (!color) (swappedTrace p)))
        (inc (totalRed (!rc) (swappedTrace ref),totalBlue (!rc) (swappedTrace ref)))) =
    height (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref))) (inc a) := by
  rw [swap_totalRed,swap_totalBlue,swap_totalRed,swap_totalBlue]
  change height (swapV (inc a)) (swapV (minus (inc (totalRed color p,totalBlue color p))
    (inc (totalRed rc ref,totalBlue rc ref))))=_
  rw [swap_height,height_antisymm (inc a)]
  omega

theorem finish_right_extreme (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w v : Fin n) (p ref : List (Step n)) (color rc : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (oldIso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (sizeRef : ref.length+1≤6*n)
    (a d : Fiber.G) (apos : 0<len (inc a)) (dpos : 0<len (inc d))
    (an : a.1+a.2≤n) (dn : d.1+d.2≤n) (pos : 0<detN d a)
    (oneSide : ∀ v c, SimpleCycle G v c → 0≤detN (circleVector c) a)
    (neighbor : ∀ v c, SimpleCycle G v c → detN (circleVector c) a≠0 → 0≤detN (circleVector c) d)
    (small : height
      (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref))) (inc a)
         ≤(sectorH n:Int)*detN d a)
    (long : cubicCap n<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let G' := swappedGraph G
  let U' := swappedInput U
  let a' := swappedVector a
  let d' := swappedVector d
  have pos' : 0<detN a' d' := by
    rw [show detN a' d'= -detN a d from swap_det a d]
    have e := height_antisymm (inc a) (inc d)
    change detN a d= -detN d a at e
    omega
  have ap' : 0<len (inc a') := by simp [len,inc,a',swappedVector] at apos ⊢; omega
  have dp' : 0<len (inc d') := by simp [len,inc,d',swappedVector] at dpos ⊢; omega
  have an' : a'.1+a'.2≤n := by simp [a',swappedVector]; omega
  have dn' : d'.1+d'.2≤n := by simp [d',swappedVector]; omega
  have os : ∀ v c, SimpleCycle G' v c → 0≤detN a' (circleVector c) := by
    intro v c hc
    have h := swap_simple_actual hc
    change SimpleCycle (swappedGraph (swappedGraph G)) v (swappedTrace c) at h
    rw [graph_swap_twice] at h
    have k := oneSide v (swappedTrace c) h
    rw [swap_circleVector] at k
    have e := swap_det a (swappedVector (circleVector c))
    rw [swap_vector_twice] at e
    have anti := height_antisymm (inc a) (inc (swappedVector (circleVector c)))
    change detN a (swappedVector (circleVector c))= -detN (swappedVector (circleVector c)) a at anti
    change 0≤detN (swappedVector a) (circleVector c)
    omega
  have ne : ∀ v c, SimpleCycle G' v c → detN a' (circleVector c)≠0 → 0≤detN d' (circleVector c) := by
    intro v c hc neq
    have h := swap_simple_actual hc
    change SimpleCycle (swappedGraph (swappedGraph G)) v (swappedTrace c) at h
    rw [graph_swap_twice] at h
    have e := swap_det a (swappedVector (circleVector c))
    rw [swap_vector_twice] at e
    have anti := height_antisymm (inc a) (inc (swappedVector (circleVector c)))
    change detN a (swappedVector (circleVector c))= -detN (swappedVector (circleVector c)) a at anti
    have nn : detN (circleVector (swappedTrace c)) a≠0 := by
      rw [swap_circleVector]
      change detN (swappedVector a) (circleVector c)≠0 at neq
      omega
    have k := neighbor v (swappedTrace c) h nn
    rw [swap_circleVector] at k
    have e2 := swap_det d (swappedVector (circleVector c))
    rw [swap_vector_twice] at e2
    have anti2 := height_antisymm (inc d) (inc (swappedVector (circleVector c)))
    change detN d (swappedVector (circleVector c))= -detN (swappedVector (circleVector c)) d at anti2
    change 0≤detN (swappedVector d) (circleVector c)
    omega
  have iso' : IsPoint (inputSet G' U' (totalRed (!color) (swappedTrace p)) (totalBlue (!color) (swappedTrace p))) w := by
    rw [swap_totalRed,swap_totalBlue]
    exact swap_isolation G U _ _ w oldIso
  have sz : (swappedTrace ref).length+1≤6*n := by simpa using sizeRef
  have long' : cubicCap n<totalRed (!color) (swappedTrace p)+totalBlue (!color) (swappedTrace p) := by
    rw [swap_totalRed,swap_totalBlue,Nat.add_comm]; exact long
  have small' : height (inc a')
      (minus (inc (totalRed (!color) (swappedTrace p),totalBlue (!color) (swappedTrace p)))
        (inc (totalRed (!rc) (swappedTrace ref),totalBlue (!rc) (swappedTrace ref))))
      ≤(sectorH n:Int)*detN a' d' := by
    change height (inc (swappedVector a)) _≤(sectorH n:Int)*detN (swappedVector a) (swappedVector d)
    rw [swap_old_ref_height,swap_det]
    have anti := height_antisymm (inc a) (inc d)
    change detN a d= -detN d a at anti
    rw [anti,Int.neg_neg]
    exact small
  obtain ⟨j,i,cap,iso⟩ := finish_left_extreme G' U' (swap_pack G pack) u w v (swappedTrace p) (swappedTrace ref)
    (!color) (!rc) (swap_inputHit hit) (swap_trace_actual tr) iso' sz a' d' ap' dp' an' dn' pos' os ne small' long'
  refine ⟨i,j,by omega,?_⟩
  intro z
  have r := iso z
  rw [show inputSet G' U' j i z=inputSet G U i j z from swap_support G U i j z] at r
  exact r

theorem finish_right_small_sector (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (u w uref : Fin n) (p ref : List (Step n))
    (color rc : Bool)
    (hit : entry U color u=true) (tr : Trace G u p w)
    (rhit : entry U rc uref=true) (rtr : Trace G uref ref w)
    (sizeRef : ref.length+1≤6*n)
    (anchored : ∀ v c, SimpleCycle G v c → ∃ z, z∈vertices c ∧ z∈uref::vertices ref)
    (ua ub : Fin n) (qa qb : List (Step n))
    (ca : SimpleCycle G ua qa) (cb : SimpleCycle G ub qb)
    (pos : 0<detN (circleVector qa) (circleVector qb))
    (adj : ∀ v c, SimpleCycle G v c →
        0≤detN (circleVector c) (circleVector qa) ∨ 0≤detN (circleVector qb) (circleVector c))
    (iso : IsPoint (inputSet G U (totalRed color p) (totalBlue color p)) w)
    (lat : Span (selectedVectors G (fun _ _ => True))
       (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref))))
    (small0 : 0≤height
        (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref))) (inc (circleVector qb)))
    (small : height
        (minus (inc (totalRed color p,totalBlue color p)) (inc (totalRed rc ref,totalBlue rc ref))) (inc (circleVector qb))
         ≤(sectorH n:Int)*detN (circleVector qa) (circleVector qb))
    (long : cubicCap n<totalRed color p+totalBlue color p) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let G' := swappedGraph G
  let U' := swappedInput U
  have ca' := swap_simple_actual cb
  have cb' := swap_simple_actual ca
  have posEq : detN (circleVector (swappedTrace qb)) (circleVector (swappedTrace qa))=detN (circleVector qa) (circleVector qb) := by
    rw [swap_circleVector,swap_circleVector,swap_det]
    have e := height_antisymm (inc (circleVector qb)) (inc (circleVector qa))
    change detN (circleVector qb) (circleVector qa)= -detN (circleVector qa) (circleVector qb) at e
    omega
  have pos' : 0<detN (circleVector (swappedTrace qb)) (circleVector (swappedTrace qa)) := by rwa [posEq]
  have adj' : ∀ v c, SimpleCycle G' v c →
      0≤detN (circleVector c) (circleVector (swappedTrace qb)) ∨ 0≤detN (circleVector (swappedTrace qa)) (circleVector c) := by
    intro v c hc
    have h := swap_simple_actual hc
    change SimpleCycle (swappedGraph (swappedGraph G)) v (swappedTrace c) at h
    rw [graph_swap_twice] at h
    rcases adj v (swappedTrace c) h with one|two
    · right
      rw [swap_circleVector]
      have e := swap_det (circleVector qa) (swappedVector (circleVector c))
      rw [swap_vector_twice] at e
      rw [swap_circleVector] at one
      have anti := height_antisymm (inc (circleVector qa)) (inc (swappedVector (circleVector c)))
      change detN (circleVector qa) (swappedVector (circleVector c))= -detN (swappedVector (circleVector c)) (circleVector qa) at anti
      omega
    · left
      rw [swap_circleVector]
      have e := swap_det (swappedVector (circleVector c)) (circleVector qb)
      rw [swap_vector_twice] at e
      rw [swap_circleVector] at two
      have anti := height_antisymm (inc (swappedVector (circleVector c))) (inc (circleVector qb))
      change detN (swappedVector (circleVector c)) (circleVector qb)= -detN (circleVector qb) (swappedVector (circleVector c)) at anti
      omega
  have anchor' : ∀ v c, SimpleCycle G' v c → ∃ z, z∈vertices c ∧ z∈uref::vertices (swappedTrace ref) := by
    intro v c hc
    have h := swap_simple_actual hc
    change SimpleCycle (swappedGraph (swappedGraph G)) v (swappedTrace c) at h
    rw [graph_swap_twice] at h
    simpa only [swap_vertices] using anchored v (swappedTrace c) h
  have iso' : IsPoint (inputSet G' U' (totalRed (!color) (swappedTrace p)) (totalBlue (!color) (swappedTrace p))) w := by
    rw [swap_totalRed,swap_totalBlue]
    exact swap_isolation G U _ _ w iso
  have lat' : Span (selectedVectors G' (fun _ _=>True))
       (minus (inc (totalRed (!color) (swappedTrace p),totalBlue (!color) (swappedTrace p)))
          (inc (totalRed (!rc) (swappedTrace ref),totalBlue (!rc) (swappedTrace ref)))) := by
    rw [swap_totalRed,swap_totalBlue,swap_totalRed,swap_totalBlue]
    exact swap_span G lat
  have small0' : 0≤height (inc (circleVector (swappedTrace qb)))
       (minus (inc (totalRed (!color) (swappedTrace p),totalBlue (!color) (swappedTrace p)))
          (inc (totalRed (!rc) (swappedTrace ref),totalBlue (!rc) (swappedTrace ref)))) := by
    rw [swap_circleVector,swap_old_ref_height]
    exact small0
  have small' : height (inc (circleVector (swappedTrace qb)))
       (minus (inc (totalRed (!color) (swappedTrace p),totalBlue (!color) (swappedTrace p)))
          (inc (totalRed (!rc) (swappedTrace ref),totalBlue (!rc) (swappedTrace ref))))
       ≤(sectorH n:Int)*detN (circleVector (swappedTrace qb)) (circleVector (swappedTrace qa)) := by
    rw [posEq,swap_circleVector,swap_old_ref_height]
    exact small
  have long' : cubicCap n<totalRed (!color) (swappedTrace p)+totalBlue (!color) (swappedTrace p) := by
    rw [swap_totalRed,swap_totalBlue,Nat.add_comm]; exact long
  have sz : (swappedTrace ref).length+1≤6*n := by simpa using sizeRef
  obtain ⟨j,i,cap,iso⟩ := finish_left_small_sector G' U' (swap_pack G pack) u w uref
    (swappedTrace p) (swappedTrace ref) (!color) (!rc)
    (swap_inputHit hit) (swap_trace_actual tr) (swap_inputHit rhit) (swap_trace_actual rtr) sz
    anchor' ub ua (swappedTrace qb) (swappedTrace qa) ca' cb' pos' adj' iso' lat' small0' small' long'
  refine ⟨i,j,by omega,?_⟩
  intro z
  have r := iso z
  rw [show inputSet G' U' j i z=inputSet G U i j z from swap_support G U i j z] at r
  exact r

end ILR.G2Jan01
#print axioms ILR.G2Jan01.finish_right_extreme
#print axioms ILR.G2Jan01.finish_right_small_sector
