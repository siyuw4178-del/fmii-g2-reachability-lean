import G2Jan01StrictInjectThetaRoutes
import G2Jan01StrictNewFullGapExtras

namespace ILR.G2Jan01.Strict
open Sparse _root_.G2Jan01.Sparse

theorem int_cramer_nonnegative {a b r q x y : Int} (qp : 0<q) (det : q=a*b-r)
    (lNonneg : 0≤a*y-x) (kNonneg : 0≤b*x-r*y) (phase : q∣a*y-x) :
    ∃ k l : Nat,x=(k:Int)*a+(l:Int)*r ∧ y=(k:Int)+(l:Int)*b := by
  obtain ⟨l,he⟩ := phase
  let k := y-l*b
  have lp : 0≤l := by
    by_contra no
    have neg : q*l<0 := mul_neg_of_pos_of_neg qp (by omega)
    omega
  have key : q*k=b*x-r*y := by
    calc
      _=q*y-(q*l)*b := by unfold k; ring
      _=q*y-(a*y-x)*b := by rw [←he]
      _=b*x-r*y := by rw [det]; ring
  have kp : 0≤k := by
    by_contra no
    have neg : q*k<0 := mul_neg_of_pos_of_neg qp (by omega)
    omega
  refine ⟨k.toNat,l.toNat,?_⟩
  rw [Int.toNat_of_nonneg kp,Int.toNat_of_nonneg lp]
  constructor
  · rw [det] at he
    have he' : a*y-x=a*b*l-r*l := by
      calc
        _=(a*b-r)*l := he
        _=_ := by ring
    unfold k
    linear_combination -he'
  · unfold k
    ring

/-- Every real phi match deep enough inside the actual two-cycle cone
is genuinely attained. This is a constructive finite trace theorem,
with the paid root prefix and suffix explicitly included. -/
theorem inject_theta_late_saturation (S : InjectThetaSpec) (u v : Fin S.N)
    (R B : Nat) (rLate : 8*S.H≤R) (bLate : 8*S.H≤B)
    (ratio1 : R≤2*B) (ratio2 : 2*B≤3*R)
    (phase : S.sigma v=(S.sigma u+(S.a:Int)*B-R)%S.Q) :
    ∃ p,Trace S.graph u p v ∧ redCount p=R ∧ blueCount p=B := by
  obtain ⟨pre,hp,hP⟩ := inject_theta_to_root S u
  obtain ⟨suf,hs,hS⟩ := inject_theta_from_root S v
  obtain ⟨c1,hc1,rc1,bc1⟩ := inject_theta_short_lap S
  obtain ⟨c2,hc2,rc2,bc2⟩ := inject_theta_long_lap S
  let preCost := redCount pre+redCount suf
  let blueCost := blueCount pre+blueCount suf
  let x : Int := (R:Int)-preCost
  let y : Int := (B:Int)-blueCost
  have cntP := counts_length pre
  have cntS := counts_length suf
  have cR : preCost≤2*S.H := by unfold preCost; omega
  have cB : blueCost≤2*S.H := by unfold blueCost; omega
  have x0 : 0≤x := by unfold x; omega
  have y0 : 0≤y := by unfold y; omega
  have xup : x≤R := by unfold x; omega
  have yup : y≤B := by unfold y; omega
  have xlow : 3*(R:Int)≤4*x := by unfold x; omega
  have ylow : 3*(B:Int)≤4*y := by unfold y; omega
  have ha := S.smallRA; have hr := S.bigR; have hb := S.bigB; have rb := S.smallRB
  have a4 : 4≤(S.a:Int) := by omega
  have ar := product_bound y0 a4
  have lNonneg : 0≤(S.a:Int)*y-x := by omega
  have twox : y≤2*x := by omega
  have e1 := product_bound (a:=(S.r:Int)) (by omega) twox
  have e2 := product_bound (a:=x) x0 (show 2*(S.r:Int)≤(S.b:Int) by omega)
  have kNonneg : 0≤(S.b:Int)*x-S.r*y := by
    have er1 : (2*x)*(S.r:Int)=2*((S.r:Int)*x) := by ring
    have er2 : (2*(S.r:Int))*x=2*((S.r:Int)*x) := by ring
    rw [er1,mul_comm y (S.r:Int)] at e1
    rw [er2] at e2
    omega
  have base := inject_theta_trace_phase S (hp.append hs)
  have eBase : phaseWeight (S.a:Int) (pre++suf)=(S.a:Int)*blueCost-preCost := by
    simp [phaseWeight,redCount_append,blueCount_append,preCost,blueCost]
  rw [eBase] at base
  have equal : (S.sigma u+((S.a:Int)*B-R))%S.Q =
      (S.sigma u+((S.a:Int)*blueCost-preCost))%S.Q := by
    have e1 : S.sigma u+((S.a:Int)*B-R)=S.sigma u+(S.a:Int)*B-R := by ring
    rw [e1,←phase,base]
  have hd := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp equal
  have hphase : S.Q∣(S.a:Int)*y-x := by
    apply Int.dvd_of_emod_eq_zero
    have E : (S.a:Int)*y-x=
      (S.sigma u+((S.a:Int)*B-R))-(S.sigma u+((S.a:Int)*blueCost-preCost)) := by
      unfold x y
      ring
    rw [E]
    exact hd
  have qpos : 0<S.Q := modulus_pos (theta_shape (hv_two_gap S.hv))
  have det : S.Q=(S.a:Int)*S.b-S.r := by unfold InjectThetaSpec.Q thetaMod; ring
  obtain ⟨k,l,hx,hy⟩ := int_cramer_nonnegative qpos det lNonneg kNonneg hphase
  let p := pre++repeated c1 k++repeated c2 l++suf
  have tr : Trace S.graph u p v := ((hp.append (repeat_trace hc1 k)).append (repeat_trace hc2 l)).append hs
  refine ⟨p,tr,?_⟩
  have rEq : (R:Int)-(preCost:Int)=(k:Int)*S.a+(l:Int)*S.r := hx
  have bEq : (B:Int)-(blueCost:Int)=(k:Int)+(l:Int)*S.b := hy
  have rq : R=preCost+k*S.a+l*S.r := by
    have e : (R:Int)=(preCost:Int)+(k:Int)*S.a+(l:Int)*S.r := by omega
    exact_mod_cast e
  have bq : B=blueCost+k+l*S.b := by
    have e : (B:Int)=(blueCost:Int)+(k:Int)+(l:Int)*S.b := by omega
    exact_mod_cast e
  simp [p,redCount_append,blueCount_append,repeat_red,repeat_blue,rc1,bc1,rc2,bc2]
  unfold preCost at rq
  unfold blueCost at bq
  omega

theorem inject_theta_late_iff (S : InjectThetaSpec) (u v : Fin S.N)
    (R B : Nat) (rLate : 8*S.H≤R) (bLate : 8*S.H≤B)
    (ratio1 : R≤2*B) (ratio2 : 2*B≤3*R) :
    (∃ p,Trace S.graph u p v ∧ redCount p=R ∧ blueCount p=B) ↔
      S.sigma v=(S.sigma u+(S.a:Int)*B-R)%S.Q := by
  constructor
  · rintro ⟨p,tr,rp,bp⟩
    have h := inject_theta_trace_phase S tr
    simpa [phaseWeight,rp,bp,sub_eq_add_neg,add_assoc] using h
  · exact inject_theta_late_saturation S u v R B rLate bLate ratio1 ratio2

/-- From the true injection vertex e=U2, the exact residue test is both
necessary and sufficient in the stated late balanced region. -/
theorem inject_theta_entry_late_iff (S : InjectThetaSpec) (v : Fin S.N)
    (R B : Nat) (rLate : 8*S.H≤R) (bLate : 8*S.H≤B)
    (ratio1 : R≤2*B) (ratio2 : 2*B≤3*R) :
    (∃ p,Trace S.graph S.entry p v ∧ redCount p=R ∧ blueCount p=B) ↔
      S.sigma v=((S.a:Int)-2+(S.a:Int)*B-R)%S.Q := by
  rw [inject_theta_late_iff S S.entry v R B rLate bLate ratio1 ratio2,new_theta_entry_sigma]

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.int_cramer_nonnegative
#print axioms ILR.G2Jan01.Strict.inject_theta_late_saturation
#print axioms ILR.G2Jan01.Strict.inject_theta_late_iff
#print axioms ILR.G2Jan01.Strict.inject_theta_entry_late_iff

