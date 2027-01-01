import G2Jan01StrictRailIsolation
import G2Jan01StrictHVPort
import G2Jan01K2ColorSwap

namespace ILR.G2Jan01.Strict
open _root_.G2Jan01.Sparse

/-- Color transposition is an actual operation on every edge of the
physical rail, with all traces and color counts swapped. -/
def SwappedRailHit (k r b : Nat) : Prop :=
  ∃ p,Trace (swappedGraph (diamondRail k)) (railRoot k) p (railSink k) ∧
    redCount p=r ∧ blueCount p=b

theorem swapped_rail_hit (k r b : Nat) :
    SwappedRailHit k r b ↔ RailHit k b r := by
  constructor
  · rintro ⟨p,tr,rp,bp⟩
    have h := swap_trace_actual tr
    rw [graph_swap_twice] at h
    exact ⟨swappedTrace p,h,by rw [swap_red,bp],by rw [swap_blue,rp]⟩
  · rintro ⟨p,tr,rp,bp⟩
    exact ⟨swappedTrace p,swap_trace_actual tr,by rw [swap_red,bp],by rw [swap_blue,rp]⟩

theorem swapped_rail_two_holes (k r b : Nat) :
    SwappedRailHit k r b ↔ r=2*k+1 ∧ b≤2*k+3 ∧ b≠1 ∧ b≠2*k+2 := by
  rw [swapped_rail_hit,rail_two_holes]

def phaseWeight (a : Int) (p : List (Step n)) : Int :=
  a*(blueCount p : Int)-(redCount p : Int)

def HRailPort (a : Int) (k : Nat) (x : Int) : Prop :=
  ∃ p,Trace (diamondRail k) (railRoot k) p (railSink k) ∧
    x=a-2+a*(2*(k:Int)+1)-phaseWeight a p

def VRailPort (a b rho : Int) (k : Nat) (x : Int) : Prop :=
  ∃ p,Trace (swappedGraph (diamondRail k)) (railRoot k) p (railSink k) ∧
    x=(b-2)*a-rho-(2*(k:Int)+1)-phaseWeight a p

/-- The paper's horizontal interval-with-two-holes is not an assumed
phase dictionary: it is produced by the exact trace spectrum of a real
rail of the same dimension and with literal colored edge counts. -/
theorem horizontal_rail_port_exact {a x : Int} {k : Nat}
    (ak : a=2*(k:Int)+1) :
    HRailPort a k x ↔ HorizontalPort a x := by
  constructor
  · rintro ⟨p,tr,eq⟩
    have hh := (rail_two_holes k _ _).1 ⟨p,tr,rfl,rfl⟩
    obtain ⟨B,R,N1,N2⟩ := hh
    have bcast : (blueCount p:Int)=2*(k:Int)+1 := by exact_mod_cast B
    have E : x=a-2+(redCount p:Int) := by simp [phaseWeight,bcast] at eq; omega
    unfold HorizontalPort
    omega
  · rintro ⟨lo,hi,n1,n2⟩
    let r := (x-(a-2)).toNat
    have rc : (r:Int)=x-(a-2) := Int.toNat_of_nonneg (by omega)
    have rb : r≤2*k+3 := by omega
    have r1 : r≠1 := by omega
    have r2 : r≠2*k+2 := by omega
    obtain ⟨p,tr,rp,bp⟩ := (rail_two_holes k r (2*k+1)).2 ⟨rfl,rb,r1,r2⟩
    refine ⟨p,tr,?_⟩
    have bc : (blueCount p:Int)=2*(k:Int)+1 := by exact_mod_cast bp
    have rr : (redCount p:Int)=(r:Int) := by exact_mod_cast rp
    simp [phaseWeight,bc,rr,rc]
    omega

/-- The swapped physical rail realizes precisely the arithmetic vertical
port list (reverse indexing s=b-2-blue). The required exact parity
identity b=2k+6 is explicit; no approximation to b is substituted. -/
theorem vertical_rail_port_exact {a b rho x : Int} {k : Nat}
    (bk : b=2*(k:Int)+6) :
    VRailPort a b rho k x ↔ VerticalPort a b rho x := by
  constructor
  · rintro ⟨p,tr,eq⟩
    obtain ⟨R,B,N1,N2⟩ := (swapped_rail_two_holes k _ _).1 ⟨p,tr,rfl,rfl⟩
    have rc : (redCount p:Int)=2*(k:Int)+1 := by exact_mod_cast R
    have E : x=(b-2-(blueCount p:Int))*a-rho := by
      rw [eq,phaseWeight,rc]
      ring
    let s := b-2-(blueCount p:Int)
    exact ⟨s,by dsimp[s]; omega,by dsimp[s]; omega,by dsimp[s]; omega,
      by dsimp[s]; omega,E⟩
  · rintro ⟨s,s1,sb,ne1,ne2,eq⟩
    let y := (b-2-s).toNat
    have yc : (y:Int)=b-2-s := Int.toNat_of_nonneg (by omega)
    have yb : y≤2*k+3 := by omega
    have y1 : y≠1 := by omega
    have y2 : y≠2*k+2 := by omega
    obtain ⟨p,tr,rp,bp⟩ := (swapped_rail_two_holes k (2*k+1) y).2 ⟨rfl,yb,y1,y2⟩
    refine ⟨p,tr,?_⟩
    have rr : (redCount p:Int)=2*(k:Int)+1 := by exact_mod_cast rp
    have bb : (blueCount p:Int)=(y:Int) := by exact_mod_cast bp
    rw [eq,phaseWeight,rr,bb,yc]
    ring

/-- Exact true-selector realization of the H/V arithmetic port contract.
For each nonzero residue an actual horizontal/vertical rail trace and a
theta label witness exist. Zero is excluded for *all* actual output words.
The later fixed prefix tuning and true theta terminal saturation are
separate bridges; they are not silently assumed here. -/
theorem true_hv_selector_cover {a b rho d : Int} {kH kV : Nat}
    (h : HVShape a b rho) (ak : a=2*(kH:Int)+1) (bk : b=2*(kV:Int)+6)
    (d0 : 0≤d) (dq : d<thetaMod a b rho) :
    (∃ y x : Int,RotLabel a b rho y ∧
      (HRailPort a kH x ∨ VRailPort a b rho kV x) ∧ (y-x)%thetaMod a b rho=d) ↔ d≠0 := by
  simp only [horizontal_rail_port_exact ak,vertical_rail_port_exact bk]
  exact horizontal_vertical_cover_iff h d d0 dq

/-- Fixed two-coordinate phase can always be tuned by an actual pair
of nonnegative monochromatic lengths. The arithmetic bound is explicit;
a and b are the physical theta side parameters. -/
theorem phase_tuning (h : HVShape a b rho) (z : Int)
    (z0 : 0≤z) (zq : z<thetaMod a b rho) :
    ∃ s t : Nat,(s:Int)<a ∧ (t:Int)≤b ∧ a*(t:Int)-(s:Int)=z := by
  have ap : 0<a := by have := h.r3; have := h.twoR; omega
  have rr := h.r3
  let t := (z+a-1)/a
  let s := a*t-z
  have de := Int.emod_add_ediv (z+a-1) a
  have mod0 := Int.emod_nonneg (z+a-1) (by omega : a≠0)
  have modA := Int.emod_lt_of_pos (z+a-1) ap
  have E : (z+a-1)%a+a*t=z+a-1 := de
  have s0 : 0≤s := by unfold s; omega
  have sa : s<a := by unfold s; omega
  have t0 : 0≤t := Int.ediv_nonneg (by omega) (by omega)
  have qdef : thetaMod a b rho=b*a-rho := rfl
  have tb : t≤b := by
    by_contra ne
    have e := product_bound (a:=a) (by omega) (show b+1≤t by omega)
    have f : (b+1)*a=b*a+a := by ring
    have g : a*t=t*a := by ring
    omega
  refine ⟨s.toNat,t.toNat,?_⟩
  rw [Int.toNat_of_nonneg s0,Int.toNat_of_nonneg t0]
  exact ⟨sa,tb,by unfold s; omega⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.swapped_rail_two_holes
#print axioms ILR.G2Jan01.Strict.horizontal_rail_port_exact
#print axioms ILR.G2Jan01.Strict.vertical_rail_port_exact
#print axioms ILR.G2Jan01.Strict.true_hv_selector_cover
#print axioms ILR.G2Jan01.Strict.phase_tuning

