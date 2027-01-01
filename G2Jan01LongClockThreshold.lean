import G2Jan01LongClockComplete
import Mathlib.Data.Nat.Prime.Basic

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
variable {m : Nat} {S : Spec m} {d pad : Nat}

theorem point_main_info (dp : 0<d) (i j : Nat) (v : Node S d pad) :
    IsPoint (inputSet (graph S d pad) (inputs S d pad 0) i j) (encode v) ↔
    MainInfo i j v ∧ ∀ w : Node S d pad, MainInfo i j w→w=v := by
  constructor
  · intro pt
    refine ⟨(main_support_exact dp i j v).mp pt.hit,?_⟩
    intro w hw
    have hit := (main_support_exact dp i j w).mpr hw
    rw [pt (encode w)] at hit
    have e : encode w=encode v := by simpa [single] using hit
    have h := congrArg decode e
    simpa using h
  · rintro ⟨hv,no⟩ z
    apply Bool.eq_iff_iff.mpr
    have e : encode (decode z)=z := encode_decode z
    rw [←e,main_support_exact dp i j (decode z)]
    simp only [single,decide_eq_true_eq]
    constructor
    · intro h
      rw [no _ h]
    · intro h
      have same := congrArg decode h
      simp at same
      simpa [same] using hv

theorem clock_positive_difference {v : Fin (2*d)} {i j : Nat}
    (h : MainInfo i j (.clock v : Node S d pad)) : j<i := by
  obtain ⟨t,rfl,rfl⟩ := h
  have hv := v.isLt
  by_cases e : v.val≤d
  · simp [Nat.min_eq_left e,Nat.sub_eq_zero_of_le e]; omega
  · have h : d≤v.val := by omega
    simp [Nat.min_eq_right h]
    omega

theorem min_sub_sum (v d : Nat) : min v d+(v-d)=v := by
  by_cases h : v≤d
  · simp [Nat.min_eq_left h,Nat.sub_eq_zero_of_le h]
  · rw [Nat.min_eq_right (by omega : d≤v)]
    omega

theorem clock_first_atom (dp : 0<d) (v : Fin (2*d)) :
    IsPoint (inputSet (graph S d pad) (inputs S d pad 0) (1+min v.val d) (v.val-d))
      (encode (.clock v : Node S d pad)) := by
  let i := 1+min v.val d
  let j := v.val-d
  have hv : MainInfo i j (.clock v : Node S d pad) := ⟨0,by simp [i],by simp [j]⟩
  have lt : j<i := clock_positive_difference hv
  have small : j<d := by dsimp [j]; have := v.isLt; omega
  apply (point_main_info dp i j (.clock v)).mpr
  refine ⟨hv,?_⟩
  intro w hw
  cases w with
  | clock w =>
    obtain ⟨t,hr,hb⟩ := hw
    have counts : i+j=1+v.val := by
      dsimp [i,j]
      have := min_sub_sum v.val d
      omega
    have sum : i+j=1+2*(d*t)+w.val := by
      have e := min_sub_sum w.val d
      omega
    have zero : t=0 := by
      by_contra h
      have h1 : 1≤t := Nat.pos_of_ne_zero h
      have h2 := Nat.mul_le_mul_left d h1
      simp at h2
      have := v.isLt
      omega
    subst t
    have eq : w=v := Fin.ext (by simp at sum; omega)
    rw [eq]
  | target =>
    obtain ⟨_,hr,hb⟩ := hw
    omega
  | pre u =>
    have hu := u.isLt
    change i=u.val+1-Dlead d ∧ j=min (u.val+1) (Dlead d) at hw
    by_cases e : u.val+1≤Dlead d
    · have h0 : i=0 := by omega
      omega
    · have h : Dlead d≤u.val+1 := by omega
      rw [Nat.min_eq_right h] at hw
      simp [Dlead] at hw
      omega
  | mask u =>
    have hu := u.isLt
    change i=u.val ∧ j=1 at hw
    omega
  | feed u =>
    change i=Dlead d+u.val ∧ j=Dlead d+1 at hw
    simp [Dlead] at hw
    omega
  | petal k u =>
    obtain ⟨a,b,hr,hb,_⟩ := hw
    simp [Dlead] at hb
    omega
  | pad u => exact False.elim hw

theorem clock_target_first_lower (dp : 0<d) (i j : Nat)
    (iso : IsPoint (inputSet (graph S d pad) (inputs S d pad 0) i j) (encode (.target : Node S d pad))) :
    ∃ t : Nat, 2≤t ∧ i=1+d*t ∧ j=1+d*t := by
  obtain ⟨hit,no⟩ := (point_main_info dp i j (.target : Node S d pad)).mp iso
  obtain ⟨t,hr,hb⟩ := hit
  refine ⟨t,?_,hr,hb⟩
  by_contra h
  have ht : t=0 ∨ t=1 := by omega
  rcases ht with rfl|rfl
  · have hm : MainInfo i j (.mask (1:Fin 2) : Node S d pad) := by simp [MainInfo,hr,hb]
    have bad := no _ hm
    contradiction
  · let v : Fin (2*Dlead d) := ⟨2*Dlead d-1,by simp [Dlead]; omega⟩
    have hd : Dlead d≤v.val+1 := by simp [Dlead,v]; omega
    have hp : MainInfo i j (.pre v : Node S d pad) := by
      change i=v.val+1-Dlead d ∧ j=min (v.val+1) (Dlead d)
      rw [Nat.min_eq_right hd]
      simp [hr,hb,Dlead,v]
      omega
    have bad := no _ hp
    contradiction

theorem petal_shift_diag (dp : 0<d) (j : Nat) (late : Dlead d+d≤j)
    (k : Fin m) (v : Fin (sizePetal S k)) :
    MainInfo j j (.petal k v : Node S d pad) ↔ PaidPetal S k v (j-Dlead d) (j-Dlead d) := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    have x : a=j-Dlead d := by omega
    have y : b=j-Dlead d := by omega
    rwa [x,y] at h
  · intro h
    exact ⟨j-Dlead d,j-Dlead d,by omega,by omega,h⟩

/-- Same original input channel, full support at the actual long-clock
target. No late competitor outside the true old petal components is
possible. The residue test is the archived actual PaidPetal theorem. -/
theorem target_late_exact (d2 : 2≤d) (j : Nat) (late : Dlead d+d≤j)
    (coord : ∃ t : Nat, j=1+d*t)
    (h : ∀ k : Fin m, Shape S k)
    (cop : ∀ k, Nat.gcd (S.q k) (S.a k-1)=1)
    (bud : ClockBudget S) (dT : S.T<d) :
    IsPoint (inputSet (graph S d pad) (inputs S d pad 0) j j) (encode (.target : Node S d pad)) ↔
      ∀ k : Fin m,S.q k∣(j-Dlead d) := by
  have dp : 0<d := by omega
  have cut (k : Fin m) :
      (∀ w : Fin (sizePetal S k), ¬MainInfo j j (.petal k w : Node S d pad)) ↔ S.q k∣j-Dlead d := by
    have h0 : 6*S.a k≤j-Dlead d := by have := (bud k).1; omega
    have h1 : 4*S.b k+2≤j-Dlead d := by have := (bud k).2; omega
    rw [←petal_clear_exact_div S k (h k) (cop k) (j-Dlead d) h0 h1]
    simp only [petal_shift_diag dp j late]
  rw [point_main_info dp]
  constructor
  · rintro ⟨_,no⟩ k
    apply (cut k).mp
    intro v hv
    have eq := no _ hv
    contradiction
  · intro div
    obtain ⟨t,ht⟩ := coord
    refine ⟨⟨t,ht,ht⟩,?_,⟩
    intro v hv
    cases v with
    | target => rfl
    | clock v => exact False.elim ((Nat.lt_irrefl j) (clock_positive_difference hv))
    | pre v =>
      change j=v.val+1-Dlead d ∧ j=min (v.val+1) (Dlead d) at hv
      have h := Nat.min_le_right (v.val+1) (Dlead d)
      omega
    | mask v =>
      change j=v.val ∧ j=1 at hv
      simp [Dlead] at late
      omega
    | feed v =>
      change j=Dlead d+v.val ∧ j=Dlead d+1 at hv
      omega
    | petal k v => exact False.elim (((cut k).mpr (div k)) v hv)
    | pad v => exact False.elim hv

open scoped BigOperators

def product (S : Spec m) : Nat := ((List.finRange m).map S.q).prod

theorem list_coprime_product (d : Nat) (L : List Nat) (h : ∀ x∈L,Nat.Coprime d x) :
    Nat.Coprime d L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.prod_cons]; exact (h x (by simp)).mul_right (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem list_product_pos (L : List Nat) (h : ∀ x∈L,0<x) : 0<L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih => rw [List.prod_cons]; exact Nat.mul_pos (h x (by simp)) (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem list_product_divides (L : List Nat) (j : Nat) (pair : L.Pairwise Nat.Coprime) :
    L.prod∣j ↔ ∀ x∈L,x∣j := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨qr,pair⟩ := List.pairwise_cons.mp pair
    change q*L.prod∣j ↔ ∀ x∈q::L,x∣j
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) h
      · exact (ih pair).mp (Nat.dvd_trans (Nat.dvd_mul_left _ _) h) _ hx
    · intro h
      exact (list_coprime_product q L qr).mul_dvd_of_dvd_of_dvd (h q (by simp))
        ((ih pair).mpr (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem product_divides (S : Spec m) (j : Nat) (pair : ((List.finRange m).map S.q).Pairwise Nat.Coprime) :
    product S∣j ↔ ∀ k : Fin m,S.q k∣j := by
  rw [product,list_product_divides _ _ pair]
  constructor
  · intro h k
    exact h _ (List.mem_map.mpr ⟨k,by simp,rfl⟩)
  · intro h x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact h k

theorem product_pos (S : Spec m) (sh : ∀ k,Shape S k) : 0<product S := by
  apply list_product_pos
  intro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact (sh k).qpos

theorem product_coprime (S : Spec m) (d : Nat) (cop : ∀ k,Nat.Coprime d (S.q k)) :
    Nat.Coprime d (product S) := by
  apply list_coprime_product
  intro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact cop k

def firstIndex (S : Spec m) (d : Nat) : Nat := 2*(Dlead d+d*product S)

theorem target_first_bound (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,Nat.gcd (S.q k) (S.a k-1)=1)
    (pair : ((List.finRange m).map S.q).Pairwise Nat.Coprime)
    (cop : ∀ k,Nat.Coprime d (S.q k))
    (bud : ClockBudget S) (dT : S.T<d)
    (i j : Nat)
    (iso : IsPoint (inputSet (graph S d pad) (inputs S d pad 0) i j) (encode (.target : Node S d pad))) :
    firstIndex S d≤i+j := by
  obtain ⟨t,ht,hr,hb⟩ := clock_target_first_lower (by omega : 0<d) i j iso
  have hmul : d≤d*(t-1) := by
    have e := Nat.mul_le_mul_left d (show 1≤t-1 by omega)
    simpa using e
  have hsplit : d*t=d+d*(t-1) := by
    have e := congrArg (fun x => d*x) (show t=1+(t-1) by omega)
    simpa [Nat.mul_add] using e
  have he : j-Dlead d=d*(t-1) := by simp [hb,Dlead,hsplit]; omega
  have late : Dlead d+d≤j := by simp [hb,Dlead,hsplit]; omega
  have hmain := (target_late_exact (S:=S) (d:=d) (pad:=pad) d2 j late ⟨t,hb⟩ sh slope bud dT).mp (by simpa [hr,hb] using iso)
  have prod := (product_divides S (j-Dlead d) pair).mpr hmain
  have dj : d∣j-Dlead d := ⟨t-1,he⟩
  have both := (product_coprime S d cop).mul_dvd_of_dvd_of_dvd dj prod
  have le := Nat.le_of_dvd (show 0<j-Dlead d by omega) both
  unfold firstIndex
  omega

theorem target_first_attained (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,Nat.gcd (S.q k) (S.a k-1)=1)
    (pair : ((List.finRange m).map S.q).Pairwise Nat.Coprime)
    (bud : ClockBudget S) (dT : S.T<d) :
    IsPoint (inputSet (graph S d pad) (inputs S d pad 0) (Dlead d+d*product S) (Dlead d+d*product S))
      (encode (.target : Node S d pad)) := by
  have hp := product_pos S sh
  have le := Nat.mul_le_mul_left d hp
  simp at le
  have late : Dlead d+d≤Dlead d+d*product S := by omega
  have coord : ∃ t : Nat, Dlead d+d*product S=1+d*t := ⟨product S+1,by simp [Dlead,Nat.mul_add]; omega⟩
  apply (target_late_exact d2 _ late coord sh slope bud dT).mpr
  rw [show Dlead d+d*product S-Dlead d=d*product S by omega]
  exact (product_divides S _ pair).mp (Nat.dvd_mul_left _ _)

/-- Complete finite lower construction, *all* original states have a
singleton at or before the exact first target length, arbitrary paid
isolated padding allowed. Original W1 long-clock graph and input
already identified, no prime distribution assumption. -/
theorem exact_first_index (d2 : 2≤d) (sh : ∀ k,Shape S k)
    (slope : ∀ k,Nat.gcd (S.q k) (S.a k-1)=1)
    (pair : ((List.finRange m).map S.q).Pairwise Nat.Coprime)
    (cop : ∀ k,Nat.Coprime d (S.q k))
    (bud : ClockBudget S) (dT : S.T<d) (N : Nat) :
    IsReachableIn (graph S d pad) (inputs S d pad) N ↔ firstIndex S d≤N := by
  have dp : 0<d := by omega
  have pp := product_pos S sh
  have big : 2*d≤firstIndex S d := by unfold firstIndex Dlead; omega
  constructor
  · intro h
    obtain ⟨k,i,j,hpos,lim,iso⟩ := h.2 (encode (.target : Node S d pad))
    have main : k=0 := by
      by_contra ne
      exact (no_private_main ne i.val j.val (.target : Node S d pad) (by simp [Private])) iso.hit
    subst k
    exact Nat.le_trans (target_first_bound d2 sh slope pair cop bud dT _ _ iso) lim
  · intro le
    refine ⟨by omega,?_⟩
    intro v
    rw [←encode_decode v]
    let x := decode v
    change ∃ k : Fin (cost S d pad+1), ∃ i j : Fin (N+1), 0<i.val+j.val ∧ i.val+j.val≤N ∧
      IsPoint (inputSet (graph S d pad) (inputs S d pad k) i.val j.val) (encode x)
    cases x with
    | clock v =>
      let i := 1+min v.val d
      let j := v.val-d
      have su : i+j=1+v.val := by dsimp [i,j]; have := min_sub_sum v.val d; omega
      have h : i+j≤N := by have := v.isLt; omega
      exact ⟨0,⟨i,by omega⟩,⟨j,by omega⟩,by change 0<i+j; omega,by exact h,clock_first_atom dp v⟩
    | target =>
      let j := Dlead d+d*product S
      have hj : 2*j≤N := le
      exact ⟨0,⟨j,by omega⟩,⟨j,by omega⟩,by change 0<j+j; dsimp [j,Dlead]; omega,
        by change j+j≤N; omega,target_first_attained d2 sh slope pair bud dT⟩
    | pre v => exact ⟨(encode (.pre v)).succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; omega,private_atom _ True.intro⟩
    | mask v => exact ⟨(encode (.mask v)).succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; omega,private_atom _ True.intro⟩
    | feed v => exact ⟨(encode (.feed v)).succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; omega,private_atom _ True.intro⟩
    | petal k v => exact ⟨(encode (.petal k v)).succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; omega,private_atom _ True.intro⟩
    | pad v => exact ⟨(encode (.pad v)).succ,⟨1,by omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; omega,private_atom _ True.intro⟩

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.clock_first_atom
#print axioms ILR.G2Jan01.LongClock.target_late_exact
#print axioms ILR.G2Jan01.LongClock.target_first_bound
#print axioms ILR.G2Jan01.LongClock.exact_first_index

