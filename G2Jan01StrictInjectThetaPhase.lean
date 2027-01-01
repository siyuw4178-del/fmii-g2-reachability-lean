import G2Jan01StrictInjectThetaLabels

namespace ILR.G2Jan01.Strict
open Sparse _root_.G2Jan01.Sparse

theorem sigma_zero (S : InjectThetaSpec) {v : Fin S.N} (e : v.val=0) :
    S.sigma v=(S.a:Int) := by simp [InjectThetaSpec.sigma,e]

theorem sigma_u (S : InjectThetaSpec) {v : Fin S.N} (v0 : 0<v.val) (va : v.val<S.a) :
    S.sigma v=(S.a:Int)-v.val := by simp [InjectThetaSpec.sigma,show v.val≠0 by omega,va]

theorem sigma_u_last (S : InjectThetaSpec) {v : Fin S.N} (va : v.val=S.a) :
    S.sigma v=(S.a:Int)+1 := by
  have ha:=S.smallRA; have hr:=S.bigR
  simp [InjectThetaSpec.sigma,va,show S.a≠0 by omega]

theorem sigma_v_red (S : InjectThetaSpec) {v : Fin S.N} (va : S.a<v.val)
    (vr : v.val≤S.a+S.r) : S.sigma v=3*(S.a:Int)-v.val := by
  simp [InjectThetaSpec.sigma,show v.val≠0 by omega,show ¬v.val<S.a by omega,
    show v.val≠S.a by omega,vr]

theorem sigma_v_last (S : InjectThetaSpec) {v : Fin S.N} (vN : v.val+1=S.N) :
    S.sigma v=0 := by
  have ha:=S.smallRA; have hr:=S.bigR; have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  simp [InjectThetaSpec.sigma,show v.val≠0 by omega,show ¬v.val<S.a by omega,
    show v.val≠S.a by omega,show ¬v.val≤S.a+S.r by omega,vN]

theorem sigma_v_blue (S : InjectThetaSpec) {v : Fin S.N} (vr : S.a+S.r<v.val)
    (last : v.val+1<S.N) : S.sigma v=((v.val:Int)-S.a-S.r+2)*S.a-S.r := by
  simp [InjectThetaSpec.sigma,show v.val≠0 by omega,show ¬v.val<S.a by omega,
    show v.val≠S.a by omega,show ¬v.val≤S.a+S.r by omega,show v.val+1≠S.N by omega]

theorem new_red_phase (S : InjectThetaSpec) (u v : Fin S.N) (e : S.graph.red u v=true) :
    S.sigma v=S.sigma u-1 := by
  have hr:=S.bigR; have ha:=S.smallRA; have hb:=S.bigB
  simp [InjectThetaSpec.graph] at e
  rcases e with ⟨ua,ev⟩|⟨ua,ev⟩|⟨ul,ur,ev⟩
  · have v0 : 0<v.val := by omega
    have va : v.val<S.a := by omega
    rw [sigma_u S v0 va]
    by_cases z : u.val=0
    · rw [sigma_zero S z]
      omega
    · rw [sigma_u S (by omega) (by omega)]
      omega
  · rw [sigma_zero S ev,sigma_u_last S ua]
    omega
  · rw [sigma_v_red S (by omega) (by omega),sigma_v_red S (by omega) (by omega)]
    omega

theorem new_blue_phase (S : InjectThetaSpec) (u v : Fin S.N) (e : S.graph.blue u v=true) :
    S.sigma v=S.sigma u+S.a ∨ S.sigma v=S.sigma u+S.a-S.Q := by
  have hr:=S.bigR; have ha:=S.smallRA; have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have Qdef : S.Q=(S.b:Int)*S.a-S.r := rfl
  simp [InjectThetaSpec.graph] at e
  rcases e with ⟨ua,ev⟩|⟨u1,ev⟩|⟨ur,⟨uN,ev⟩|⟨uN,ev⟩⟩
  · left
    rw [sigma_u_last S ev,sigma_u S (by omega) (by omega)]
    omega
  · left
    rw [sigma_u S (v:=u) (by omega) (by omega),sigma_v_red S (v:=v) (by omega) (by omega)]
    omega
  · by_cases mid : u.val=S.a+S.r
    · left
      rw [sigma_v_red S (v:=u) (by omega) (by omega),sigma_v_blue S (v:=v) (by omega) (by omega)]
      have E : (v.val:Int)-S.a-S.r+2=3 := by omega
      rw [E]
      omega
    · by_cases last : v.val+1=S.N
      · right
        rw [sigma_v_last S last,sigma_v_blue S (by omega) uN,Qdef]
        have E : (u.val:Int)-S.a-S.r+2=(S.b:Int)-1 := by omega
        rw [E]
        ring
      · left
        rw [sigma_v_blue S (v:=v) (by omega) (by omega),sigma_v_blue S (v:=u) (by omega) uN]
        have E : (v.val:Int)=(u.val:Int)+1 := by omega
        rw [E]
        ring
  · left
    rw [sigma_v_last S uN,sigma_zero S ev]
    omega

/-- Every physical edge changes the injected theta's normalized phase
by its actual signed weight. The only nontrivial wrap is q. -/
theorem inject_theta_edge_phase (S : InjectThetaSpec) (c : Bool) (u v : Fin S.N)
    (e : edge S.graph c u v=true) :
    S.sigma v=(S.sigma u+(if c then -1 else (S.a:Int)))%S.Q := by
  have bnd := sigma_bounds S v
  cases c
  · change S.graph.blue u v=true at e
    simp only [Bool.false_eq_true,if_false]
    rcases new_blue_phase S u v e with h|h
    · rw [←h,Int.emod_eq_of_lt bnd.1 bnd.2]
    · have E : S.sigma u+S.a=S.sigma v+S.Q := by omega
      rw [E,Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod,Int.emod_eq_of_lt bnd.1 bnd.2]
  · change S.graph.red u v=true at e
    simp only [if_true]
    have h := new_red_phase S u v e
    rw [show S.sigma u + (-1)=S.sigma v by omega,Int.emod_eq_of_lt bnd.1 bnd.2]

/-- The modular phase law holds for every actual trace with both counts,
not merely for shortest representatives or a formal label table. -/
theorem inject_theta_trace_phase (S : InjectThetaSpec) {u v : Fin S.N} {p : List (Step S.N)}
    (tr : Trace S.graph u p v) :
    S.sigma v=(S.sigma u+phaseWeight (S.a:Int) p)%S.Q := by
  induction tr with
  | nil u =>
    have h := sigma_bounds S u
    simpa [phaseWeight,redCount,blueCount] using (Int.emod_eq_of_lt h.1 h.2).symm
  | @cons u w v c p ev tail ih =>
    have h := inject_theta_edge_phase S c u w ev
    have E : phaseWeight (S.a:Int) ((c,w)::p)=
        (if c then -1 else (S.a:Int))+phaseWeight (S.a:Int) p := by
      cases c <;> simp [phaseWeight,redCount,blueCount,Int.mul_add] <;> ring
    rw [E,←Int.add_assoc,←Int.emod_add_emod,h.symm,ih]

theorem injected_theta_entry_phase_trace (S : InjectThetaSpec) {v : Fin S.N} {p : List (Step S.N)}
    (tr : Trace S.graph S.entry p v) :
    S.sigma v=((S.a:Int)-2+phaseWeight (S.a:Int) p)%S.Q := by
  rw [inject_theta_trace_phase S tr,new_theta_entry_sigma]

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.new_red_phase
#print axioms ILR.G2Jan01.Strict.new_blue_phase
#print axioms ILR.G2Jan01.Strict.inject_theta_trace_phase
#print axioms ILR.G2Jan01.Strict.injected_theta_entry_phase_trace

