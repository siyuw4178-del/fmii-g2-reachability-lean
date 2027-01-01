import G2Jan01StrictNewThetaGaps
import G2Jan01StrictRailIsolation

namespace ILR.G2Jan01.Strict
open Sparse _root_.G2Jan01.Sparse

structure InjectThetaSpec where
  a : Nat
  b : Nat
  r : Nat
  bigB : 6≤b
  bigR : 3≤r
  smallRA : 2*r≤a
  smallRB : 2*r≤b

def InjectThetaSpec.old (S : InjectThetaSpec) : ThetaSpec where
  a:=S.a
  b:=S.b
  r:=S.r
  shape:=⟨by have := S.bigR; have := S.smallRA; omega,
    by have := S.bigB; omega,by have := S.bigR; omega,
    by have := S.bigR; have := S.smallRA; omega,S.smallRB⟩

def InjectThetaSpec.N (S : InjectThetaSpec) : Nat := thetaN S.a S.b S.r

def InjectThetaSpec.Q (S : InjectThetaSpec) : Int := thetaMod (S.a:Int) (S.b:Int) (S.r:Int)

theorem InjectThetaSpec.hv (S : InjectThetaSpec) : HVShape (S.a:Int) (S.b:Int) (S.r:Int) :=
  ⟨by exact_mod_cast S.bigB,by exact_mod_cast S.bigR,by exact_mod_cast S.smallRA⟩

/-- Literal vertices: o=0, t=1, U_i=i (2<=i<=a), V_j=a+1+j
(0<=j<=r+b-3). The two real cycle words are R^(a-1) B R
and R B R^(r-1) B^(b-1), sharing precisely the first red edge. -/
def InjectThetaSpec.graph (S : InjectThetaSpec) : Graph S.N :=
  ⟨fun u v=>decide ((u.val+1<S.a ∧ v.val=u.val+1) ∨
        (u.val=S.a ∧ v.val=0) ∨
        (S.a+1≤u.val ∧ u.val<S.a+S.r ∧ v.val=u.val+1)),
   fun u v=>decide ((u.val+1=S.a ∧ v.val=S.a) ∨
        (u.val=1 ∧ v.val=S.a+1) ∨
        (S.a+S.r≤u.val ∧
          ((u.val+1<S.N ∧ v.val=u.val+1) ∨ (u.val+1=S.N ∧ v.val=0))))⟩

def InjectThetaSpec.entry (S : InjectThetaSpec) : Fin S.N :=
  ⟨2,by have := S.bigR;have := S.bigB;have := S.smallRA;unfold N thetaN;omega⟩

/-- Exact canonical label of each physical state, already normalized. -/
def InjectThetaSpec.sigma (S : InjectThetaSpec) (v : Fin S.N) : Int :=
  if v.val=0 then S.a
  else if v.val<S.a then (S.a:Int)-v.val
  else if v.val=S.a then (S.a:Int)+1
  else if v.val≤S.a+S.r then 3*(S.a:Int)-v.val
  else if v.val+1=S.N then 0
  else ((v.val:Int)-S.a-S.r+2)*S.a-S.r

theorem sigma_cases (S : InjectThetaSpec) (v : Fin S.N) :
    (v.val=0 ∧ S.sigma v=S.a) ∨
    (0<v.val ∧ v.val<S.a ∧ S.sigma v=(S.a:Int)-v.val) ∨
    (v.val=S.a ∧ S.sigma v=(S.a:Int)+1) ∨
    (S.a<v.val ∧ v.val≤S.a+S.r ∧ S.sigma v=3*(S.a:Int)-v.val) ∨
    (v.val+1=S.N ∧ S.sigma v=0) ∨
    (S.a+S.r<v.val ∧ v.val+1<S.N ∧
       S.sigma v=((v.val:Int)-S.a-S.r+2)*S.a-S.r) := by
  have vb := v.isLt
  have ha := S.smallRA; have hr := S.bigR; have hb := S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  unfold InjectThetaSpec.sigma
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨by omega,by assumption,rfl⟩)
    · split
      · exact Or.inr (Or.inr (Or.inl ⟨by assumption,rfl⟩))
      · split
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by assumption,rfl⟩)))
        · split
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption,rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl⟩))))

theorem sigma_in_label (S : InjectThetaSpec) (v : Fin S.N) :
    NewLabel (S.a:Int) (S.b:Int) (S.r:Int) (S.sigma v) := by
  have vb := v.isLt
  have ha := S.smallRA; have hr := S.bigR; have hb := S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  rcases sigma_cases S v with ⟨z,e⟩|⟨lo,hi,e⟩|⟨eq,e⟩|⟨lo,hi,e⟩|⟨z,e⟩|⟨lo,hi,e⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inr ⟨(v.val:Int)-S.a-S.r+2,by omega,by omega,e⟩)

theorem sigma_bounds (S : InjectThetaSpec) (v : Fin S.N) :
    0≤S.sigma v ∧ S.sigma v<S.Q := by
  have e := new_label_bounds S.hv (sigma_in_label S v)
  change 0≤S.sigma v ∧ S.sigma v<thetaMod (S.a:Int) (S.b:Int) (S.r:Int)
  have ha := S.smallRA; have hr := S.bigR
  omega

/-- Physical vertices of the new theta carry pairwise distinct phases,
including the last V vertex carrying residue zero. -/
theorem sigma_injective (S : InjectThetaSpec) : Function.Injective S.sigma := by
  intro u v eq
  apply Fin.ext
  have ha := S.smallRA; have hr := S.bigR; have hb := S.bigB
  have Ndef : S.N=S.a+S.b+S.r-1 := rfl
  have ap : 0<(S.a:Int) := by omega
  have range (z : Fin S.N) (h : S.a+S.r<z.val) (j : z.val+1<S.N)
      (e : S.sigma z=((z.val:Int)-S.a-S.r+2)*S.a-S.r) :
      3*(S.a:Int)-S.r≤S.sigma z := by
    have bound := product_bound (a:=(S.a:Int)) (by omega)
      (show 3≤(z.val:Int)-S.a-S.r+2 by omega)
    omega
  have eff (z : Fin S.N) (h : S.a+S.r<z.val) (j : z.val+1<S.N)
      (e : S.sigma z=((z.val:Int)-S.a-S.r+2)*S.a-S.r) :
      2*(S.a:Int)<S.sigma z := by have k:=range z h j e;omega
  rcases sigma_cases S u with ⟨u0,eu⟩|⟨u0,ua,eu⟩|⟨ua,eu⟩|⟨ua,ur,eu⟩|⟨uN,eu⟩|⟨ur,uN,eu⟩ <;>
    rcases sigma_cases S v with ⟨v0,ev⟩|⟨v0,va,ev⟩|⟨va,ev⟩|⟨va,vr,ev⟩|⟨vN,ev⟩|⟨vr,vN,ev⟩ <;>
    first
      | omega
      | have h := eff u ur uN eu; omega
      | have h := eff v vr vN ev; omega
      | have ee : ((u.val:Int)-S.a-S.r+2)*(S.a:Int)=((v.val:Int)-S.a-S.r+2)*(S.a:Int) := by omega
        have ek : (u.val:Int)-S.a-S.r+2=(v.val:Int)-S.a-S.r+2 := mul_right_cancel₀ (by omega : (S.a:Int)≠0) ee
        omega

theorem sigma_image_exact (S : InjectThetaSpec) (y : Int) :
    (∃ v : Fin S.N,S.sigma v=y) ↔ NewLabel (S.a:Int) (S.b:Int) (S.r:Int) y := by
  constructor
  · rintro ⟨v,rfl⟩
    exact sigma_in_label S v
  · intro lab
    have ha := S.smallRA; have hr := S.bigR; have hb := S.bigB
    have Ndef : S.N=S.a+S.b+S.r-1 := rfl
    rcases lab with ⟨lo,hi⟩|⟨lo,hi⟩|⟨j,j3,jb,eq⟩
    · by_cases yz : y=0
      · let v : Fin S.N := ⟨S.N-1,by omega⟩
        refine ⟨v,?_⟩
        have e0 : v.val≠0 := by dsimp[v];omega
        have e1 : ¬v.val<S.a := by dsimp[v];omega
        have e2 : v.val≠S.a := by dsimp[v];omega
        have e3 : ¬v.val≤S.a+S.r := by dsimp[v];omega
        have e4 : v.val+1=S.N := by dsimp[v];omega
        simp [InjectThetaSpec.sigma,e0,e1,e2,e3,e4,yz]
      · by_cases ya : y=(S.a:Int)
        · exact ⟨⟨0,by omega⟩,by simp [InjectThetaSpec.sigma,ya]⟩
        · by_cases yp : y=(S.a:Int)+1
          · let v : Fin S.N := ⟨S.a,by omega⟩
            refine ⟨v,?_⟩
            have e0 : v.val≠0 := by dsimp[v]; omega
            simp [InjectThetaSpec.sigma,e0,v,yp]
          · let v : Fin S.N := ⟨((S.a:Int)-y).toNat,by omega⟩
            have ev : (v.val:Int)=(S.a:Int)-y := Int.toNat_of_nonneg (by omega)
            have e0 : v.val≠0 := by omega
            have e1 : v.val<S.a := by omega
            exact ⟨v,by simp [InjectThetaSpec.sigma,e0,e1,ev]⟩
    · let v : Fin S.N := ⟨(3*(S.a:Int)-y).toNat,by omega⟩
      have ev : (v.val:Int)=3*(S.a:Int)-y := Int.toNat_of_nonneg (by omega)
      have e0 : v.val≠0 := by omega
      have e1 : ¬v.val<S.a := by omega
      have e2 : v.val≠S.a := by omega
      have e3 : v.val≤S.a+S.r := by omega
      exact ⟨v,by simp [InjectThetaSpec.sigma,e0,e1,e2,e3,ev]⟩
    · let v : Fin S.N := ⟨((S.a:Int)+S.r+j-2).toNat,by omega⟩
      have ev : (v.val:Int)=(S.a:Int)+S.r+j-2 := Int.toNat_of_nonneg (by omega)
      have e0 : v.val≠0 := by omega
      have e1 : ¬v.val<S.a := by omega
      have e2 : v.val≠S.a := by omega
      have e3 : ¬v.val≤S.a+S.r := by omega
      have e4 : v.val+1≠S.N := by omega
      refine ⟨v,?_⟩
      simp [InjectThetaSpec.sigma,e0,e1,e2,e3,e4,ev,eq]
      ring_nf
      simp

theorem new_theta_entry_sigma (S : InjectThetaSpec) : S.sigma S.entry=(S.a:Int)-2 := by
  have ha:=S.smallRA; have hr:=S.bigR
  have le : 2<S.a := by omega
  simp [InjectThetaSpec.sigma,InjectThetaSpec.entry,le]

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.sigma_in_label
#print axioms ILR.G2Jan01.Strict.sigma_injective
#print axioms ILR.G2Jan01.Strict.sigma_image_exact
#print axioms ILR.G2Jan01.Strict.new_theta_entry_sigma

