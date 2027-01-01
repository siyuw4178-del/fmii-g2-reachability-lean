import G2Jan01W1CanonicalBank

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

noncomputable def shortPath (G : Graph n) (x y : Fin n) : List (Step n) := by
  classical
  exact if h : Reaches G x y then (Classical.choose (show ∃ p : List (Step n),
      Trace G x p y ∧ (x::vertices p).Nodup from by
        obtain ⟨p,hp⟩ := h
        obtain ⟨D⟩ := decompose hp
        exact ⟨D.base,D.baseTrace,D.baseNodup⟩)) else []

theorem shortPath_spec {x y : Fin n} (h : Reaches G x y) :
    Trace G x (shortPath G x y) y ∧ (x::vertices (shortPath G x y)).Nodup := by
  classical
  unfold shortPath
  rw [dif_pos h]
  have e : ∃ p : List (Step n), Trace G x p y ∧ (x::vertices p).Nodup := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨D⟩ := decompose hp
    exact ⟨D.base,D.baseTrace,D.baseNodup⟩
  exact Classical.choose_spec e

theorem shortPath_budget {r x y : Fin n} (hx : SameSCC G r x) (hy : SameSCC G r y) :
    let p := shortPath G x y
    Trace G x p y ∧ InRegion (component G r) x p ∧ p.length+1≤(component G r).card := by
  have reach := reach_trans hx.2 hy.1
  have h := shortPath_spec reach
  have inside : InRegion (component G r) x (shortPath G x y) := by
    intro v hv
    apply (component_mem r v).mpr
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hx
    · obtain ⟨p,q,eq,_,hp,hq⟩ := h.1.split_at_destination hv
      exact ⟨reach_trans hx.1 ⟨_,hp⟩,reach_trans ⟨_,hq⟩ hy.2⟩
  have le := noDup_card_region h.2 inside
  exact ⟨h.1,inside,by simpa using le⟩

noncomputable def rootWords (G : Graph n) (r : Fin n) : List (List (Step n)) := by
  classical
  exact (allShortWords n (2*n)).filter (fun p=>decide (Trace G r p r ∧ 0<p.length))

theorem rootWords_spec (r : Fin n) (p : List (Step n)) :
    p∈rootWords G r ↔ Trace G r p r ∧ 0<p.length ∧ p.length≤2*n := by
  classical
  rw [rootWords,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hm,hp,hpos⟩
    have aux : ∀ k (q : List (Step n)),q∈allShortWords n k→q.length≤k := by
      intro k
      induction k with
      | zero => intro q h; simp [allShortWords] at h; simp [h]
      | succ k ih =>
        intro q h
        simp only [allShortWords,List.mem_cons,List.mem_flatMap] at h
        rcases h with rfl|⟨a,ha,h⟩
        · simp
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
          have h := ih r hr
          simp
          omega
    exact ⟨hp,hpos,aux _ _ hm⟩
  · rintro ⟨ht,hp,bl⟩
    exact ⟨mem_allShortWords p _ bl,ht,hp⟩

noncomputable def rootGcd (G : Graph n) (r : Fin n) : Nat :=
    ((rootWords G r).map List.length).foldr Nat.gcd 0

theorem rootGcd_short_loop {r : Fin n} {p : List (Step n)}
    (ht : Trace G r p r) (size : p.length≤2*n) :
    rootGcd G r∣p.length := by
  by_cases h : 0<p.length
  · exact gcd_dvd_mem _ _ (List.mem_map.mpr ⟨p,(rootWords_spec r p).mpr ⟨ht,h,size⟩,rfl⟩)
  · rw [show p.length=0 by omega]
    exact dvd_zero _

theorem base_len_difference {r x y : Fin n} {p : List (Step n)}
    (hsx : SameSCC G r x) (hsy : SameSCC G r y) (tr : Trace G x p y) :
    (rootGcd G r:Int)∣
      (shortPath G r x).length+(p.length:Int)-(shortPath G r y).length := by
  induction tr with
  | nil x =>
    simp only [List.length_nil,Int.ofNat_zero,add_zero,sub_self]
    exact dvd_zero _
  | @cons x z y c p e tail ih =>
    have hsz : SameSCC G r z :=
      ⟨reach_trans hsx.1 ⟨_,Trace.cons e (.nil _)⟩,reach_trans ⟨_,tail⟩ hsy.2⟩
    obtain ⟨a,_,aL⟩ := shortPath_budget (same_refl r) hsx
    obtain ⟨b,_,bL⟩ := shortPath_budget (same_refl r) hsz
    obtain ⟨d,_,dL⟩ := shortPath_budget hsz (same_refl r)
    have size : (component G r).card≤n := by
      simpa using Finset.card_le_card (Finset.subset_univ (component G r))
    have path1 := (a.append (Trace.cons e (.nil _))).append d
    have path2 := b.append d
    have hd1 := rootGcd_short_loop path1 (by simp; omega)
    have hd2 := rootGcd_short_loop path2 (by simp; omega)
    have hd1' := Int.ofNat_dvd.mpr hd1
    have hd2' := Int.ofNat_dvd.mpr hd2
    simp only [List.length_append,List.length_cons,List.length_nil,Int.ofNat_add,Int.ofNat_one] at hd1' hd2'
    have edgeDiv := dvd_sub hd1' hd2'
    have recDiv := ih hsz hsy
    have addDiv := dvd_add edgeDiv recDiv
    convert addDiv using 1
    simp
    omega

/-- Gcd of the actual short root closed loops divides every original
simple cycle length in the same literal SCC; this is the telescoping
A_x e B_y - A_y B_y identity from W1 §3. -/
theorem rootGcd_cycle {r x : Fin n} {p : List (Step n)}
    (hs : SameSCC G r x) (cyc : SimpleCycle G x p) :
    rootGcd G r∣p.length := by
  have h := base_len_difference hs hs cyc.2.1
  have eq : ((shortPath G r x).length:Int)+p.length-(shortPath G r x).length=p.length := by omega
  rw [eq] at h
  exact Int.ofNat_dvd.mp h

theorem rootGcd_positive {r x : Fin n} {p : List (Step n)}
    (hs : SameSCC G r x) (cyc : SimpleCycle G x p) : 0<rootGcd G r := by
  have div := rootGcd_cycle hs cyc
  by_contra h
  have z : rootGcd G r=0 := by omega
  rw [z,zero_dvd_iff] at div
  exact (Nat.ne_of_gt cyc.1) div

theorem rootGcd_same_ends {r x y : Fin n} {p q : List (Step n)}
    (hsx : SameSCC G r x) (hsy : SameSCC G r y)
    (h : Trace G x p y) (j : Trace G x q y) :
    (rootGcd G r:Int)∣(p.length:Int)-q.length := by
  have a := base_len_difference hsx hsy h
  have b := base_len_difference hsx hsy j
  have hh := dvd_sub a b
  convert hh using 1
  omega

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.rootGcd_cycle
#print axioms ILR.G2Jan01.W1.rootGcd_positive
#print axioms ILR.G2Jan01.W1.rootGcd_same_ends
#print axioms ILR.G2Jan01.W1.shortPath_budget
