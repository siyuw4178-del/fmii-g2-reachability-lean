
import G2Jan01PinnedMain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace ILR.G2Pinned

def weight (q a x y : Nat) : ZMod q := (a : ZMod q)*y-x

theorem weight_add (q a x y u v : Nat) :
    weight q a (x+u) (y+v) = weight q a x y + weight q a u v := by
  simp [weight, Nat.cast_add]
  ring

namespace BNode
variable {a r b q : Nat}

def phase (q : Nat) : BNode a r b → ZMod q
  | .hub => 0
  | .u i => -(i.val : ZMod q)-1
  | .v i => weight q a (min (i.val+1) r) (i.val+1-r)

theorem red_phase (hrp : 1 ≤ r) {v w : BNode a r b} (h : red v w) :
    phase q w = phase q v-1 := by
  cases v <;> cases w <;> simp [red] at h
  · rename_i i
    simp [phase,h]
  · rename_i j
    simp [phase,h,weight,Nat.min_eq_left hrp,show 1-r=0 by omega]
  · rename_i i j
    simp [phase,h,Nat.cast_add]
    ring
  · rename_i i j
    obtain ⟨he,hr⟩ := h
    have h1 : min (i.val+1) r = i.val+1 := by omega
    have h2 : min (j.val+1) r = j.val+1 := by omega
    have h3 : i.val+1-r=0 := by omega
    have h4 : j.val+1-r=0 := by omega
    simp only [phase,weight,h1,h2,h3,h4,Nat.cast_zero,mul_zero,zero_sub]
    rw [he]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

theorem blue_phase (hb : 2 ≤ b) (hdet : a*b=q+r)
    {v w : BNode a r b} (h : blue v w) :
    phase q w = phase q v+(a : ZMod q) := by
  cases v <;> cases w <;> simp [blue] at h
  · rename_i i
    have hh := congrArg (fun n : Nat => (n : ZMod q)) h
    simp only [Nat.cast_add,Nat.cast_one] at hh
    simp [phase,← hh]
  · rename_i i
    have hm : min (i.val+1) r = r := by omega
    have hn : i.val+1-r = b-1 := by omega
    have hz : ((b-1 : Nat) : ZMod q) = (b : ZMod q)-1 := by rw [Nat.cast_sub (by omega)]; norm_cast
    have hd := congrArg (fun n : Nat => (n : ZMod q)) hdet
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add] at hd
    change 0 = weight q a (min (i.val+1) r) (i.val+1-r)+(a : ZMod q)
    rw [hm,hn]
    simp only [weight,hz]
    calc
      (0 : ZMod q) = (a : ZMod q)*b-r := by rw [hd,sub_self]
      _ = (a : ZMod q)*(b-1)-r+a := by ring
  · rename_i i j
    obtain ⟨he,hr⟩ := h
    have hm : min (i.val+1) r = r := by omega
    have hn : min (j.val+1) r = r := by omega
    have hd : j.val+1-r = (i.val+1-r)+1 := by omega
    simp only [phase,weight,hm,hn,hd,Nat.cast_add,Nat.cast_one]
    ring

theorem phase_walk (hrp : 1 ≤ r) (hb : 2 ≤ b) (hdet : a*b=q+r) {s v : BNode a r b} {x y : Nat}
    (p : Path red blue s x y v) :
    phase q v = phase q s+weight q a x y := by
  induction p with
  | nil => simp [weight]
  | red _ h ih =>
    rw [red_phase hrp h,ih]
    simp only [weight,Nat.cast_add,Nat.cast_one]
    ring
  | blue _ h ih =>
    rw [blue_phase hb hdet h,ih]
    simp only [weight,Nat.cast_add,Nat.cast_one]
    ring

def HasPhase (q : Nat) (a r b : Nat) (s : ZMod q) : Prop :=
  ∃ v : BNode a r b, phase q v = s

theorem phase_offset (hrp : 1 ≤ r) (hb : 2 ≤ b) (hdet : a*b=q+r)
    {s v : BNode a r b} {x y u z : Nat} (p : Path red blue s u z v) :
    weight q a (x+u) (y+z) =
      (weight q a x y-phase q s) + phase q v := by
  rw [weight_add,phase_walk hrp hb hdet p]
  ring

theorem diagonal_weight (q a t : Nat) :
    weight q a (3+t) (2+t) = (2*(a : ZMod q)-3)+((a : ZMod q)-1)*t := by
  simp only [weight,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- This quantifies over every endpoint of the actual bouquet continuation,
not just the shared hub and not just the all-one-color prefix. -/
theorem safe_offset_no_diagonal (hrp : 1 ≤ r) (hb : 2 ≤ b) (hdet : a*b=q+r)
    {s v : BNode a r b} {x y u z t : Nat}
    (hP : q ∣ t)
    (safe : ¬ HasPhase q a r b (2*(a : ZMod q)-3-(weight q a x y-phase q s)))
    (hx : x+u = 3+t) (hy : y+z = 2+t) :
    ¬ Path red blue s u z v := by
  intro p
  have h := phase_offset hrp hb hdet (x := x) (y := y) p
  have ht := (ZMod.natCast_zmod_eq_zero_iff_dvd t q).2 hP
  rw [hx,hy,diagonal_weight,ht,mul_zero,add_zero] at h
  apply safe
  exact ⟨v, by linear_combination -h⟩

theorem complete_source_phases [NeZero q] (ha : 0 < a) (hr : 1 ≤ r) (hb : 2 ≤ b)
    (hdet : a*b=q+r) (s : ZMod q) :
    ∃ (x : Fin a) (v : BNode a r b), weight q a (6+x.val) 2-phase q v = s := by
  let d : ZMod q := 2*(a : ZMod q)-6+r-s
  have hd := ZMod.val_lt d
  have hq : q ≤ a*b := by omega
  have hdiv : d.val/a < b := (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm]; omega)
  let x : Fin a := ⟨d.val % a,Nat.mod_lt _ ha⟩
  let j : Fin (r+b-1) := ⟨r+d.val/a-1,by omega⟩
  refine ⟨x,.v j,?_⟩
  have hj : j.val+1 = r+d.val/a := by
    change r+d.val/a-1+1 = r+d.val/a
    exact Nat.sub_add_cancel (Nat.le_add_right_of_le hr)
  have hmin : min (j.val+1) r = r := by rw [hj]; exact min_eq_right (Nat.le_add_right _ _)
  have hsub : j.val+1-r = d.val/a := by rw [hj]; omega
  have hh := congrArg (fun n : Nat => (n : ZMod q)) (Nat.mod_add_div d.val a)
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at hh
  change weight q a (6+d.val%a) 2 - phase q (.v j) = s
  simp only [phase,weight,hmin,hsub,Nat.cast_add,Nat.cast_ofNat]
  linear_combination -hh

end BNode

/- Exact lattice lifting with nonnegative coefficients in the paper's
t > 10m+30 window.  It is not a density heuristic. -/
theorem determinant_lift {q a r b m t cR cB : Nat}
    (hq : 0 < q) (ha : 2 ≤ a) (hrb : 2*r ≤ b) (hdet : a*b=q+r)
    (hcR : cR ≤ 6+3*m) (hcB : cB ≤ 2+2*m) (ht : 10*m+30 < t)
    (heq : weight q a (3+t) (2+t) = weight q a cR cB) :
    ∃ l k : Nat, cR+a*l+r*k = 3+t ∧ cB+l+b*k = 2+t := by
  let X : Int := 3+(t : Int)-cR
  let Y : Int := 2+(t : Int)-cB
  have det : (a : Int)*b = (q : Int)+r := by exact_mod_cast hdet
  have hz : (((a : Int)*Y-X : Int) : ZMod q) = 0 := by
    simp only [X,Y,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
    unfold weight at heq
    simp only [Nat.cast_add,Nat.cast_ofNat] at heq
    linear_combination heq
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hz
  let l : Int := Y-(b : Int)*k
  have ex : X=(a : Int)*l+r*k := by
    unfold l
    linear_combination -hk+k*det
  have ey : Y=l+b*k := by unfold l; ring
  have lo : (3+(t : Int)-(6+3*(m : Int))) ≤ X := by unfold X; omega
  have hi : Y ≤ 2+(t : Int) := by unfold Y; omega
  have loY : (t : Int)-2*(m : Int) ≤ Y := by unfold Y; omega
  have hiX : X ≤ 3+(t : Int) := by unfold X; omega
  have ax1 : (2 : Int) ≤ a := by omega
  have cm1 : (0 : Int) ≤ (t : Int)-2*(m : Int) := by omega
  have c1 : (2 : Int)*((t : Int)-2*(m : Int)) ≤ (a : Int)*((t : Int)-2*(m : Int)) :=
    mul_le_mul_of_nonneg_right ax1 cm1
  have c2 : (a : Int)*((t : Int)-2*(m : Int)) ≤ (a : Int)*Y :=
    mul_le_mul_of_nonneg_left loY (by omega)
  have hnonK : 0 ≤ (a : Int)*Y-X := by linarith
  have kn : 0 ≤ k := by
    by_contra bad
    have zz : (q : Int)*k < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  have cm2 : (0 : Int) ≤ (t : Int)-3*(m : Int)-3 := by omega
  have d1 : (2*(r : Int))*((t : Int)-3*(m : Int)-3) ≤ (b : Int)*((t : Int)-3*(m : Int)-3) :=
    mul_le_mul_of_nonneg_right (by omega) cm2
  have d2 : (b : Int)*((t : Int)-3*(m : Int)-3) ≤ (b : Int)*X :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have d3 : (r : Int)*Y ≤ (r : Int)*(2*((t : Int)-3*(m : Int)-3)) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hnonL : 0 ≤ (b : Int)*X-(r : Int)*Y := by linarith only [d1,d2,d3]
  have rel : (b : Int)*X-(r : Int)*Y = (q : Int)*l := by
    rw [ex,ey]
    linear_combination l*det
  have ln : 0 ≤ l := by
    by_contra bad
    have zz : (q : Int)*l < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  refine ⟨l.toNat,k.toNat,?_,?_⟩
  · have hxz : (cR : Int)+a*l.toNat+r*k.toNat = 3+(t : Int) := by
      rw [Int.toNat_of_nonneg ln,Int.toNat_of_nonneg kn]
      unfold X at ex
      linarith [ex]
    exact_mod_cast hxz
  · have hyz : (cB : Int)+l.toNat+b*k.toNat = 2+(t : Int) := by
      rw [Int.toNat_of_nonneg ln,Int.toNat_of_nonneg kn]
      unfold Y at ey
      linarith [ey]
    exact_mod_cast hyz

end ILR.G2Pinned

#print axioms ILR.G2Pinned.BNode.phase_walk
#print axioms ILR.G2Pinned.BNode.safe_offset_no_diagonal
#print axioms ILR.G2Pinned.BNode.complete_source_phases
#print axioms ILR.G2Pinned.determinant_lift

