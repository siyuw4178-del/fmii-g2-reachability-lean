import G2Jan01SparseThetaRoutes

/-! Actual end-to-end support criterion for one sparse theta, including all
three clock offsets. The sole phase condition is proved sufficient by
explicit physical paid prefixes/suffixes and literal closed laps. -/
namespace ILR.G2Jan01.Sparse

open _root_.G2Jan01.Sparse

private theorem toIntShape (h : NatThetaShape a b r) : ThetaShape a b r :=
  ⟨by have := h.a2; omega,by have := h.b4; omega,by have := h.r2; omega,by have := h.ra; omega⟩

theorem theta_choose_port (h : NatThetaShape a b r) {x : Int}
    (hx : thetaBoundary a b r x) :
    ∃ (c : Bool) (u : Fin (thetaN a b r)), entry (thetaEntry a b r) c u=true ∧
      (phaseLabel a b r u.val-colorWeight a c)%thetaMod a b r=x := by
  have bound := boundary_bounds (toIntShape h) hx
  rcases hx with hred | hblue
  · obtain ⟨u,hu,eq⟩ := (red_ports_exact h x).mpr hred
    refine ⟨true,u,hu,?_⟩
    change (phaseLabel a b r u.val-(-1:Int))%thetaMod a b r=x
    rw [show phaseLabel a b r u.val-(-1:Int)=x by omega]
    exact Int.emod_eq_of_lt bound.1 bound.2
  · obtain ⟨u,hu,eq⟩ := (blue_port_exact h x).mpr hblue
    exact ⟨false,u,hu,eq⟩

theorem theta_paid_endpoint (h : NatThetaShape a b r) (j d : Nat)
    (d2 : d≤2) (late : 4*thetaH a b r+8<j)
    {w u : Fin (thetaN a b r)} {c : Bool}
    (hit : entry (thetaEntry a b r) c u=true)
    (phase : (phaseLabel a b r w.val-(phaseLabel a b r u.val-colorWeight a c))%
          thetaMod a b r = ((a:Int)*j-((j+d:Nat):Int))%thetaMod a b r) :
    inputSet (literalTheta a b r) (thetaEntry a b r) (j+d) j w=true := by
  let H := thetaH a b r
  have ha := h.a2
  have hb := h.b4
  have hr := h.r2
  have rb := h.rb
  have ra := h.ra
  have aB : a≤a*b := by
    have t := Nat.mul_le_mul_left a (show 1≤b by omega)
    simpa using t
  let q := a*b-r
  have qN : q+r=a*b := Nat.sub_add_cancel (by omega)
  have qp : 0<q := by omega
  have iq : (q:Int)=thetaMod a b r := by
    have t := congrArg Int.ofNat qN
    simp only [Int.ofNat_add,Int.ofNat_mul] at t
    unfold thetaMod
    rw [Int.mul_comm (b:Int) (a:Int)]
    omega
  obtain ⟨p,pre,hP⟩ := theta_to_root h u
  obtain ⟨s,suf,hS⟩ := theta_from_root h w
  obtain ⟨turnR,cycleR,rR,bR⟩ := theta_short_lap h
  obtain ⟨turnB,cycleB,rB,bB⟩ := theta_long_lap h
  have hpath := physical_trace_phase h (pre.append suf)
  have weight : (a:Int)*totalBlue c (p++s)-totalRed c (p++s) =
     (a:Int)*blueCount (p++s)-redCount (p++s)+colorWeight a c := by
    cases c <;> simp [totalBlue,totalRed,colorWeight,Int.ofNat_add,Int.mul_add] <;> omega
  have hp : ((a:Int)*totalBlue c (p++s)-totalRed c (p++s))%thetaMod a b r =
      ((a:Int)*j-((j+d:Nat):Int))%thetaMod a b r := by
    rw [hpath,Int.emod_sub_emod] at phase
    have e : phaseLabel a b r u.val+(a:Int)*blueCount (p++s)-redCount (p++s)-
        (phaseLabel a b r u.val-colorWeight a c) =
        (a:Int)*totalBlue c (p++s)-totalRed c (p++s) := by omega
    rw [e] at phase
    exact phase
  have hd := (Int.emod_eq_emod_iff_emod_sub_eq_zero
      (m:=(a:Int)*j-((j+d:Nat):Int))
      (k:=(a:Int)*totalBlue c (p++s)-totalRed c (p++s))
      (n:=thetaMod a b r)).mp hp.symm
  have paidPhase : (q:Int) ∣ (a:Int)*((j:Int)-totalBlue c (p++s))-
       ((j:Int)+d-totalRed c (p++s)) := by
    rw [iq]
    apply Int.dvd_of_emod_eq_zero
    rw [Int.mul_sub,←Int.ofNat_add]
    have e : (a:Int)*j-(a:Int)*totalBlue c (p++s)-
        (((j+d:Nat):Int)-totalRed c (p++s)) =
        ((a:Int)*j-((j+d:Nat):Int))-((a:Int)*totalBlue c (p++s)-totalRed c (p++s)) := by omega
    rw [e]
    exact hd
  exact paid_three_line_trace hit pre suf cycleR cycleB rR bR rB bB ha rb qp qN
    d2 (H:=thetaH a b r) (by omega) late paidPhase

theorem theta_late_nonzero_iff (h : NatThetaShape a b r) (j d : Nat)
    (d2 : d≤2) (late : 4*thetaH a b r+8<j) :
    (∃ w : Fin (thetaN a b r), inputSet (literalTheta a b r) (thetaEntry a b r) (j+d) j w=true)
      ↔ ((a:Int)*j-((j+d:Nat):Int))%thetaMod a b r≠0 := by
  constructor
  · rintro ⟨w,hw⟩ hz
    have empty := physical_zero_phase_empty h (j+d) j hz w
    simp [empty] at hw
  · intro nz
    let t := ((a:Int)*j-((j+d:Nat):Int))%thetaMod a b r
    have qpos := modulus_pos (toIntShape h)
    have t0 : 0≤t := Int.emod_nonneg _ (by omega)
    have tq : t<thetaMod a b r := Int.emod_lt_of_pos _ qpos
    obtain ⟨x,y,hx,hy,eq⟩ := (theta_difference_cover (toIntShape h) t t0 tq).mpr nz
    obtain ⟨c,u,hu,ex⟩ := theta_choose_port h hx
    obtain ⟨w,ew⟩ := (real_phase_set h y).mpr hy
    refine ⟨w,theta_paid_endpoint h j d d2 late hu ?_⟩
    rw [←ew,←ex,Int.sub_emod_emod] at eq
    exact eq

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.theta_choose_port
#print axioms ILR.G2Jan01.Sparse.theta_paid_endpoint
#print axioms ILR.G2Jan01.Sparse.theta_late_nonzero_iff
