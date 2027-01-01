import G2Jan01StrictInjectThetaProps
import G2Jan01StrictInjectThetaBluePort

namespace ILR.G2Jan01.Strict
open Sparse W1 K2Skeleton _root_.G2Jan01.Sparse

/-- Signed height relative to the actual V generator (r,b) along
canonical physical prefixes. A U return is the sole positive slack Q;
every other actual edge has exactly the prescribed height difference. -/
def InjectThetaSpec.vPot (S : InjectThetaSpec) (v : Fin S.N) : Int :=
  if v.val=0 then 0
  else if v.val<S.a then (S.b:Int)*v.val
  else if v.val=S.a then (S.b:Int)*((S.a:Int)-1)-S.r
  else if v.val≤S.a+S.r then (S.b:Int)*((v.val:Int)-S.a)-S.r
  else (S.b:Int)*S.r-(S.r:Int)*((v.val:Int)-S.a-S.r+1)

theorem pot_zero (S : InjectThetaSpec) {v : Fin S.N} (z : v.val=0) : S.vPot v=0 := by
  simp [InjectThetaSpec.vPot,z]

theorem pot_u (S : InjectThetaSpec) {v : Fin S.N} (v0 : 0<v.val) (va : v.val<S.a) :
    S.vPot v=(S.b:Int)*v.val := by simp [InjectThetaSpec.vPot,show v.val≠0 by omega,va]

theorem pot_u_last (S : InjectThetaSpec) {v : Fin S.N} (va : v.val=S.a) :
    S.vPot v=(S.b:Int)*((S.a:Int)-1)-S.r := by
  have ha:=S.smallRA;have hr:=S.bigR
  simp [InjectThetaSpec.vPot,va,show S.a≠0 by omega]

theorem pot_v_red (S : InjectThetaSpec) {v : Fin S.N} (va : S.a<v.val)
    (vr : v.val≤S.a+S.r) : S.vPot v=(S.b:Int)*((v.val:Int)-S.a)-S.r := by
  simp [InjectThetaSpec.vPot,show v.val≠0 by omega,show ¬v.val<S.a by omega,
    show v.val≠S.a by omega,vr]

theorem pot_v_blue (S : InjectThetaSpec) {v : Fin S.N} (vr : S.a+S.r<v.val) :
    S.vPot v=(S.b:Int)*S.r-(S.r:Int)*((v.val:Int)-S.a-S.r+1) := by
  simp [InjectThetaSpec.vPot,show v.val≠0 by omega,show ¬v.val<S.a by omega,
    show v.val≠S.a by omega,show ¬v.val≤S.a+S.r by omega]

theorem new_theta_vpot_bounds (S : InjectThetaSpec) (v : Fin S.N) :
    0≤S.vPot v ∧ S.vPot v≤(S.b:Int)*S.N := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB;have rb:=S.smallRB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have vv := v.isLt
  have bp : 0≤(S.b:Int) := by omega
  have rp : 0≤(S.r:Int) := by omega
  have top : 0≤(S.b:Int)*S.N := by positivity
  rcases sigma_cases S v with ⟨z,_⟩|⟨lo,hi,_⟩|⟨eq,_⟩|⟨lo,hi,_⟩|⟨z,_⟩|⟨lo,hi,_⟩
  · rw [pot_zero S z]; exact ⟨le_rfl,top⟩
  · rw [pot_u S lo hi]
    exact ⟨by positivity,Int.mul_le_mul_of_nonneg_left (by omega) bp⟩
  · rw [pot_u_last S eq]
    have e := Int.mul_le_mul_of_nonneg_left (show 1≤(S.a:Int)-1 by omega) bp
    simp at e
    have g := Int.mul_le_mul_of_nonneg_left (show (S.a:Int)-1≤S.N by omega) bp
    omega
  · rw [pot_v_red S lo hi]
    have e := Int.mul_le_mul_of_nonneg_left (show 1≤(v.val:Int)-S.a by omega) bp
    simp at e
    have g := Int.mul_le_mul_of_nonneg_left (show (v.val:Int)-S.a≤S.N by omega) bp
    omega
  · have l : S.a+S.r<v.val := by omega
    rw [pot_v_blue S l]
    have E : (v.val:Int)-S.a-S.r+1=(S.b:Int)-1 := by omega
    rw [E]
    have e : (S.b:Int)*S.r-(S.r:Int)*(S.b-1)=S.r := by ring
    rw [e]
    have e := Int.mul_le_mul_of_nonneg_right (show 1≤(S.b:Int) by omega) (show 0≤(S.N:Int) by omega)
    simp at e
    omega
  · rw [pot_v_blue S lo]
    have E : (S.b:Int)*S.r-(S.r:Int)*((v.val:Int)-S.a-S.r+1)=
      (S.r:Int)*((S.b:Int)-((v.val:Int)-S.a-S.r+1)) := by ring
    rw [E]
    have l : 0≤(S.b:Int)-((v.val:Int)-S.a-S.r+1) := by omega
    have u : (S.b:Int)-((v.val:Int)-S.a-S.r+1)≤S.b := by omega
    refine ⟨Int.mul_nonneg rp l,?_⟩
    calc
      _≤(S.r:Int)*S.b := Int.mul_le_mul_of_nonneg_left u rp
      _=(S.b:Int)*S.r := by ring
      _≤_ := Int.mul_le_mul_of_nonneg_left (by omega) bp

theorem new_theta_height_edge (S : InjectThetaSpec) (c : Bool) (u v : Fin S.N)
    (e : edge S.graph c u v=true) :
    S.vPot v≤S.vPot u+(if c then (S.b:Int) else -(S.r:Int)) := by
  have hr:=S.bigR;have ha:=S.smallRA;have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have Qdef : S.Q=(S.b:Int)*S.a-S.r := rfl
  have qp : 0<S.Q := modulus_pos (theta_shape (hv_two_gap S.hv))
  cases c
  · change S.vPot v≤S.vPot u-(S.r:Int)
    change S.graph.blue u v=true at e
    simp [InjectThetaSpec.graph] at e
    rcases e with ⟨ua,ev⟩|⟨u1,ev⟩|⟨ur,⟨uN,ev⟩|⟨uN,ev⟩⟩
    · rw [pot_u_last S ev,pot_u S (by omega) (by omega)]
      have eu : (u.val:Int)=(S.a:Int)-1 := by omega
      rw [eu]
    · rw [pot_u S (v:=u) (by omega) (by omega),pot_v_red S (v:=v) (by omega) (by omega)]
      have eu : (u.val:Int)=1 := by omega
      have ev' : (v.val:Int)-S.a=1 := by omega
      rw [eu,ev']
    · by_cases mid : u.val=S.a+S.r
      · rw [pot_v_red S (v:=u) (by omega) (by omega),pot_v_blue S (v:=v) (by omega)]
        have eu : (u.val:Int)-S.a=S.r := by omega
        have ev' : (v.val:Int)-S.a-S.r+1=2 := by omega
        rw [eu,ev']
        ring_nf; exact le_rfl
      · rw [pot_v_blue S (v:=v) (by omega),pot_v_blue S (v:=u) (by omega)]
        have E : (v.val:Int)=(u.val:Int)+1 := by omega
        rw [E]
        ring_nf; exact le_rfl
    · rw [pot_zero S ev,pot_v_blue S (by omega)]
      have E : (u.val:Int)-S.a-S.r+1=(S.b:Int)-1 := by omega
      rw [E]
      ring_nf; exact le_rfl
  · change S.vPot v≤S.vPot u+(S.b:Int)
    change S.graph.red u v=true at e
    simp [InjectThetaSpec.graph] at e
    rcases e with ⟨ua,ev⟩|⟨ua,ev⟩|⟨ul,ur,ev⟩
    · rw [pot_u S (v:=v) (by omega) (by omega)]
      by_cases z : u.val=0
      · rw [pot_zero S z,show (v.val:Int)=1 by omega]
        ring_nf; exact le_rfl
      · rw [pot_u S (v:=u) (by omega) (by omega),show (v.val:Int)=(u.val:Int)+1 by omega]
        ring_nf; exact le_rfl
    · rw [pot_zero S ev,pot_u_last S ua]
      have E : (S.b:Int)*((S.a:Int)-1)-S.r+S.b=S.Q := by rw [Qdef];ring
      rw [E]
      exact qp.le
    · rw [pot_v_red S (v:=v) (by omega) (by omega),pot_v_red S (v:=u) (by omega) (by omega)]
      rw [show (v.val:Int)=(u.val:Int)+1 by omega]
      ring_nf; exact le_rfl

/-- On every original directed path the V-height is bounded below by
- b*N, irrespective of any number of real repetitions. -/
theorem new_theta_trace_height (S : InjectThetaSpec) {u v : Fin S.N} {p : List (Step S.N)}
    (tr : Trace S.graph u p v) :
    S.vPot v≤S.vPot u+(S.b:Int)*redCount p-(S.r:Int)*blueCount p := by
  induction tr with
  | nil=>simp [redCount,blueCount]
  | @cons u w v c p e tr ih=>
    have he := new_theta_height_edge S c u w e
    cases c <;> simp [redCount,blueCount,Int.ofNat_add,Int.mul_add] at he ⊢ <;> omega

theorem new_theta_trace_height_lower (S : InjectThetaSpec) {u v : Fin S.N} {p : List (Step S.N)}
    (tr : Trace S.graph u p v) :
    -((S.b:Int)*S.N)≤(S.b:Int)*redCount p-(S.r:Int)*blueCount p := by
  have h := new_theta_trace_height S tr
  have up := (new_theta_vpot_bounds S u).2
  have lo := (new_theta_vpot_bounds S v).1
  omega

/-- Actual private v-ray exclusion of any other entrance that exceeds
the paid private entrance in outward V-height by a stated safety margin.
The later private t V-laps cancel exactly, no 'large t' approximation. -/
theorem new_theta_private_v_exclusion (S : InjectThetaSpec)
    (PR PB MR MB cR cB t : Nat) (fee : cR+cB≤2*S.H)
    (guard : (S.b:Int)*((MR:Int)-PR)-(S.r:Int)*((MB:Int)-PB) >
             (S.b:Int)*(2*S.H+S.N)) :
    ¬∃ (u v : Fin S.N) (p : List (Step S.N)), Trace S.graph u p v ∧
      PR+cR+t*S.r=MR+redCount p ∧ PB+cB+t*S.b=MB+blueCount p := by
  rintro ⟨u,v,p,tr,eqr,eqb⟩
  have h := new_theta_trace_height_lower S tr
  have er : (PR:Int)+cR+t*S.r=(MR:Int)+redCount p := by exact_mod_cast eqr
  have eb : (PB:Int)+cB+t*S.b=(MB:Int)+blueCount p := by exact_mod_cast eqb
  have E : (S.b:Int)*((MR:Int)-PR)-(S.r:Int)*((MB:Int)-PB)+
      ((S.b:Int)*redCount p-(S.r:Int)*blueCount p)=
      (S.b:Int)*cR-(S.r:Int)*cB := by
    linear_combination -(S.b:Int)*er+(S.r:Int)*eb
  have u := Int.mul_le_mul_of_nonneg_left (show (cR:Int)≤2*S.H by omega)
    (show 0≤(S.b:Int) by omega)
  have v : 0≤(S.r:Int)*cB := by positivity
  have F : (S.b:Int)*(2*S.H+S.N)=(S.b:Int)*(2*S.H)+(S.b:Int)*S.N := by ring
  rw [F] at guard
  omega

theorem new_theta_packing_exact (S : InjectThetaSpec) (k : Nat) :
    PackingBound S.graph k ↔ 1≤k := by
  constructor
  · intro h
    obtain ⟨C,rc⟩ := new_theta_cyclic S
    exact h [C] (by simp)
  · intro h l d
    exact (new_theta_packing S l d).trans h

theorem new_theta_feedback_exact (S : InjectThetaSpec) (k : Nat) :
    FeedbackBound S.graph k ↔ 1≤k := by
  constructor
  · intro f
    exact (new_theta_packing_exact S k).1 (feedback_packing S.graph _ f)
  · intro h
    obtain ⟨F,sz,hit⟩ := new_theta_feedback S
    exact ⟨F,sz.trans h,hit⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.new_theta_trace_height_lower
#print axioms ILR.G2Jan01.Strict.new_theta_private_v_exclusion
#print axioms ILR.G2Jan01.Strict.new_theta_packing_exact
#print axioms ILR.G2Jan01.Strict.new_theta_feedback_exact

