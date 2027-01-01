import G2Jan01StrictInjectThetaPhase

namespace ILR.G2Jan01.Strict
open Sparse

def InjectThetaSpec.root (S : InjectThetaSpec) : Fin S.N :=
  ⟨0,by have := S.bigR;have := S.bigB;have := S.smallRA;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.uLast (S : InjectThetaSpec) : Fin S.N :=
  ⟨S.a,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.uPreLast (S : InjectThetaSpec) : Fin S.N :=
  ⟨S.a-1,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.t (S : InjectThetaSpec) : Fin S.N :=
  ⟨1,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.vStart (S : InjectThetaSpec) : Fin S.N :=
  ⟨S.a+1,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.vRedEnd (S : InjectThetaSpec) : Fin S.N :=
  ⟨S.a+S.r,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

def InjectThetaSpec.vLast (S : InjectThetaSpec) : Fin S.N :=
  ⟨S.N-1,by have := S.bigR;have := S.bigB;unfold InjectThetaSpec.N thetaN;omega⟩

@[simp] theorem root_val (S : InjectThetaSpec) : S.root.val=0 := rfl
@[simp] theorem uLast_val (S : InjectThetaSpec) : S.uLast.val=S.a := rfl
@[simp] theorem uPreLast_val (S : InjectThetaSpec) : S.uPreLast.val=S.a-1 := rfl
@[simp] theorem t_val (S : InjectThetaSpec) : S.t.val=1 := rfl
@[simp] theorem vStart_val (S : InjectThetaSpec) : S.vStart.val=S.a+1 := rfl
@[simp] theorem vRedEnd_val (S : InjectThetaSpec) : S.vRedEnd.val=S.a+S.r := rfl
@[simp] theorem vLast_val (S : InjectThetaSpec) : S.vLast.val=S.N-1 := rfl

theorem inj_u_red_chain (S : InjectThetaSpec) (u v : Fin S.N)
    (uv : u.val≤v.val) (av : v.val<S.a) :
    ∃ p, Trace S.graph u p v ∧ redCount p=v.val-u.val ∧ blueCount p=0 := by
  apply straight_trace S.graph true u v uv
  intro x y _ xv yx
  simp [edge,InjectThetaSpec.graph]
  exact Or.inl ⟨by omega,yx⟩

theorem inj_v_red_chain (S : InjectThetaSpec) (u v : Fin S.N)
    (uv : u.val≤v.val) (lu : S.a+1≤u.val) (hv : v.val≤S.a+S.r) :
    ∃ p,Trace S.graph u p v ∧ redCount p=v.val-u.val ∧ blueCount p=0 := by
  apply straight_trace S.graph true u v uv
  intro x y ux xv yx
  simp [edge,InjectThetaSpec.graph]
  exact Or.inr (Or.inr ⟨by omega,by omega,yx⟩)

theorem inj_v_blue_chain (S : InjectThetaSpec) (u v : Fin S.N)
    (uv : u.val≤v.val) (lu : S.a+S.r≤u.val) :
    ∃ p,Trace S.graph u p v ∧ redCount p=0 ∧ blueCount p=v.val-u.val := by
  apply straight_trace S.graph false u v uv
  intro x y ux xv yx
  have hy := y.isLt
  simp [edge,InjectThetaSpec.graph]
  exact Or.inr (Or.inr ⟨by omega,Or.inl ⟨by omega,yx⟩⟩)

theorem inj_u_blue_edge (S : InjectThetaSpec) : edge S.graph false S.uPreLast S.uLast=true := by
  have ha:=S.smallRA;have hr:=S.bigR
  simp [edge,InjectThetaSpec.graph]
  omega

theorem inj_u_final_edge (S : InjectThetaSpec) : edge S.graph true S.uLast S.root=true := by
  simp [edge,InjectThetaSpec.graph]

theorem inj_first_edge (S : InjectThetaSpec) : edge S.graph true S.root S.t=true := by
  have ha:=S.smallRA;have hr:=S.bigR
  simp [edge,InjectThetaSpec.graph]
  omega

theorem inj_v_start_edge (S : InjectThetaSpec) : edge S.graph false S.t S.vStart=true := by
  simp [edge,InjectThetaSpec.graph]

theorem inj_v_end_edge (S : InjectThetaSpec) : edge S.graph false S.vLast S.root=true := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  simp [edge,InjectThetaSpec.graph,InjectThetaSpec.N,thetaN]
  omega

theorem inj_u_prefix (S : InjectThetaSpec) :
    ∃ p,Trace S.graph S.root p S.uLast ∧ redCount p=S.a-1 ∧ blueCount p=1 := by
  have ha:=S.smallRA;have hr:=S.bigR
  obtain ⟨p,hp,pr,pb⟩ := inj_u_red_chain S S.root S.uPreLast (by simp) (by simp; omega)
  refine ⟨p++[(false,S.uLast)],hp.append (.cons (inj_u_blue_edge S) (.nil _)),?_⟩
  simp [pr,pb,redCount,blueCount]

theorem inj_vred_prefix (S : InjectThetaSpec) (v : Fin S.N)
    (lo : S.a+1≤v.val) (hi : v.val≤S.a+S.r) :
    ∃ p,Trace S.graph S.root p v ∧ redCount p=v.val-S.a ∧ blueCount p=1 := by
  obtain ⟨p,hp,pr,pb⟩ := inj_v_red_chain S S.vStart v (by simpa using lo) (by simp) hi
  have tr : Trace S.graph S.root [(true,S.t),(false,S.vStart)] S.vStart :=
    .cons (inj_first_edge S) (.cons (inj_v_start_edge S) (.nil _))
  refine ⟨[(true,S.t),(false,S.vStart)]++p,tr.append hp,?_⟩
  simp [pr,pb,redCount,blueCount]
  omega

theorem inj_vblue_prefix (S : InjectThetaSpec) (v : Fin S.N)
    (lo : S.a+S.r≤v.val) :
    ∃ p,Trace S.graph S.root p v ∧ redCount p=S.r ∧ blueCount p=v.val-(S.a+S.r)+1 := by
  have hr:=S.bigR
  obtain ⟨p,hp,pr,pb⟩ := inj_vred_prefix S S.vRedEnd (by simp; omega) (by simp)
  obtain ⟨q,hq,qr,qb⟩ := inj_v_blue_chain S S.vRedEnd v (by simpa using lo) (by simp)
  refine ⟨p++q,hp.append hq,?_⟩
  simp [pr,pb,qr,qb]
  omega

/-- Two genuine closed laps with exactly the intended original Parikh
vectors, not a determinant-only invented period. -/
theorem inject_theta_short_lap (S : InjectThetaSpec) :
    ∃ p,Trace S.graph S.root p S.root ∧ redCount p=S.a ∧ blueCount p=1 := by
  have ha:=S.smallRA;have hr:=S.bigR
  obtain ⟨p,hp,pr,pb⟩ := inj_u_prefix S
  refine ⟨p++[(true,S.root)],hp.append (.cons (inj_u_final_edge S) (.nil _)),?_⟩
  simp [redCount,blueCount,pr,pb]
  omega

theorem inject_theta_long_lap (S : InjectThetaSpec) :
    ∃ p,Trace S.graph S.root p S.root ∧ redCount p=S.r ∧ blueCount p=S.b := by
  have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  obtain ⟨p,hp,pr,pb⟩ := inj_vblue_prefix S S.vLast (by simp;omega)
  refine ⟨p++[(false,S.root)],hp.append (.cons (inj_v_end_edge S) (.nil _)),?_⟩
  simp [redCount,blueCount,pr,pb]
  omega

def InjectThetaSpec.H (S : InjectThetaSpec) : Nat := thetaH S.a S.b S.r

/-- Every real theta vertex has a true root prefix of length at most
max(a+1,b+r), preserving the original O(sqrt q) fee. -/
theorem inject_theta_from_root (S : InjectThetaSpec) (v : Fin S.N) :
    ∃ p,Trace S.graph S.root p v ∧ p.length≤S.H := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have va := v.isLt
  have h1 : S.a+1≤S.H := Nat.le_max_left _ _
  have h2 : S.b+S.r≤S.H := Nat.le_max_right _ _
  by_cases vu : v.val<S.a
  · obtain ⟨p,hp,pr,pb⟩ := inj_u_red_chain S S.root v (by simp) vu
    have cnt := counts_length p
    refine ⟨p,hp,?_⟩
    simp at pr
    omega
  · by_cases ve : v.val=S.a
    · have e : v=S.uLast := Fin.ext ve
      subst v
      obtain ⟨p,hp,pr,pb⟩ := inj_u_prefix S
      have cnt := counts_length p
      exact ⟨p,hp,by omega⟩
    · by_cases inner : v.val≤S.a+S.r
      · obtain ⟨p,hp,pr,pb⟩ := inj_vred_prefix S v (by omega) inner
        have cnt := counts_length p
        exact ⟨p,hp,by omega⟩
      · obtain ⟨p,hp,pr,pb⟩ := inj_vblue_prefix S v (by omega)
        have cnt := counts_length p
        exact ⟨p,hp,by omega⟩

theorem inj_vblue_home (S : InjectThetaSpec) (u : Fin S.N) (lo : S.a+S.r≤u.val) :
    ∃ p,Trace S.graph u p S.root ∧ redCount p=0 ∧ blueCount p=S.N-u.val := by
  have up := u.isLt
  obtain ⟨p,hp,pr,pb⟩ := inj_v_blue_chain S u S.vLast (by simp;omega) lo
  refine ⟨p++[(false,S.root)],hp.append (.cons (inj_v_end_edge S) (.nil _)),?_⟩
  simp [redCount,blueCount,pr,pb]
  omega

theorem inject_theta_to_root (S : InjectThetaSpec) (v : Fin S.N) :
    ∃ p,Trace S.graph v p S.root ∧ p.length≤S.H := by
  have ha:=S.smallRA;have hr:=S.bigR;have hb:=S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have va := v.isLt
  have h1 : S.a+1≤S.H := Nat.le_max_left _ _
  have h2 : S.b+S.r≤S.H := Nat.le_max_right _ _
  by_cases u : v.val<S.a
  · obtain ⟨p,hp,pr,pb⟩ := inj_u_red_chain S v S.uPreLast (by simp;omega) (by simp;omega)
    have t : Trace S.graph S.uPreLast [(false,S.uLast),(true,S.root)] S.root :=
      .cons (inj_u_blue_edge S) (.cons (inj_u_final_edge S) (.nil _))
    have cnt := counts_length p
    refine ⟨p++[(false,S.uLast),(true,S.root)],hp.append t,?_⟩
    simp [pr,pb] at cnt
    simp
    omega
  · by_cases e : v.val=S.a
    · have e' : v=S.uLast := Fin.ext e
      subst v
      exact ⟨[(true,S.root)],.cons (inj_u_final_edge S) (.nil _),by simp;omega⟩
    · by_cases inner : v.val≤S.a+S.r
      · obtain ⟨p,hp,pr,pb⟩ := inj_v_red_chain S v S.vRedEnd (by simp;omega) (by omega) (by simp)
        obtain ⟨q,hq,qr,qb⟩ := inj_vblue_home S S.vRedEnd (by simp)
        have pLen := counts_length p
        have qLen := counts_length q
        refine ⟨p++q,hp.append hq,?_⟩
        simp [pr,pb,qr,qb] at pLen qLen
        rw [List.length_append]
        omega
      · obtain ⟨p,hp,pr,pb⟩ := inj_vblue_home S v (by omega)
        have pLen := counts_length p
        exact ⟨p,hp,by omega⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.inject_theta_short_lap
#print axioms ILR.G2Jan01.Strict.inject_theta_long_lap
#print axioms ILR.G2Jan01.Strict.inject_theta_from_root
#print axioms ILR.G2Jan01.Strict.inject_theta_to_root

