import G2Jan01StrictInjectThetaLate

namespace ILR.G2Jan01.Strict
open Sparse

def InjectThetaSpec.bluePort (S : InjectThetaSpec) (k : Nat) (k3 : 3≤k) (kb : k≤S.b-1) :
    Fin S.N :=
  ⟨S.a+S.r+k-2,by
    have hr:=S.bigR;have hb:=S.bigB
    unfold InjectThetaSpec.N thetaN
    omega⟩

theorem inject_blue_port_phase (S : InjectThetaSpec) (k : Nat) (k3 : 3≤k) (kb : k≤S.b-1) :
    S.sigma (S.bluePort k k3 kb)=(k:Int)*S.a-S.r := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  let v:=S.bluePort k k3 kb
  have ndef : S.N=S.a+S.b+S.r-1 := rfl
  have ev : v.val=S.a+S.r+k-2 := rfl
  have E : (v.val:Int)-S.a-S.r+2=k := by omega
  change S.sigma v=(k:Int)*S.a-S.r
  rw [sigma_v_blue S (by omega) (by omega),E]

/-- All actual red edges at the selected physical V blue-run state
are absent. A new private red input may therefore enter this port;
no nontrivial subsequent internal path can use zero blue steps. -/
theorem inject_blue_port_red_free (S : InjectThetaSpec) (k : Nat) (k3 : 3≤k) (kb : k≤S.b-1) :
    (∀ z,S.graph.red z (S.bluePort k k3 kb)=false) ∧
    (∀ z,S.graph.red (S.bluePort k k3 kb) z=false) := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  have ndef : S.N=S.a+S.b+S.r-1 := rfl
  constructor <;> intro z <;> simp [InjectThetaSpec.graph,InjectThetaSpec.bluePort] <;> omega

theorem inject_blue_port_zero_blue (S : InjectThetaSpec) (k : Nat) (k3 : 3≤k) (kb : k≤S.b-1)
    {v : Fin S.N} {p : List (Step S.N)} (tr : Trace S.graph (S.bluePort k k3 kb) p v)
    (zero : blueCount p=0) : p=[] ∧ v=S.bluePort k k3 kb := by
  cases tr with
  | nil=>exact ⟨rfl,rfl⟩
  | @cons u w v c p e tail =>
    cases c
    · simp [blueCount] at zero
    · change S.graph.red (S.bluePort k k3 kb) w=true at e
      rw [(inject_blue_port_red_free S k k3 kb).2] at e
      contradiction

theorem inject_blue_port_entry_iff (S : InjectThetaSpec) (k : Nat) (k3 : 3≤k) (kb : k≤S.b-1)
    (v : Fin S.N) (R B : Nat) (rLate : 8*S.H≤R) (bLate : 8*S.H≤B)
    (ratio1 : R≤2*B) (ratio2 : 2*B≤3*R) :
    (∃ p,Trace S.graph (S.bluePort k k3 kb) p v ∧ redCount p=R ∧ blueCount p=B) ↔
      S.sigma v=((k:Int)*S.a-S.r+(S.a:Int)*B-R)%S.Q := by
  rw [inject_theta_late_iff S _ _ R B rLate bLate ratio1 ratio2,inject_blue_port_phase]

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.inject_blue_port_phase
#print axioms ILR.G2Jan01.Strict.inject_blue_port_red_free
#print axioms ILR.G2Jan01.Strict.inject_blue_port_zero_blue
#print axioms ILR.G2Jan01.Strict.inject_blue_port_entry_iff

