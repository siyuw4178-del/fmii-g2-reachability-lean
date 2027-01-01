import G2Jan01SparseThetaCover
import G2Jan01StrictCore

namespace ILR.G2Jan01.Strict
open _root_.G2Jan01.Sparse

structure TwoGapShape (a b r : Int) : Prop where
  a4 : 4≤a
  b5 : 5≤b
  r2 : 2≤r
  ra : r≤a-2

theorem theta_shape (h : TwoGapShape a b r) : ThetaShape a b r :=
  ⟨by have := h.a4; omega,by have := h.b5; omega,by have := h.r2; omega,h.ra⟩

def BaseCovered (a b r d : Int) : Prop :=
  ∃ s t : Int,thetaLabel a b r s ∧ 0≤t ∧ t≤a-2 ∧ (s-t)%thetaMod a b r=d

def GapCovered (a b r k d : Int) : Prop :=
  ∃ s x : Int,thetaLabel a b r s ∧ k*a≤x ∧ x≤(k+1)*a-2 ∧ (s-x)%thetaMod a b r=d

def BaseHole (a b d : Int) : Prop :=
  ∃ j : Int,2≤j ∧ j≤b-2 ∧ d=j*a

theorem product_bound {a i j : Int} (ap : 0≤a) (ij : i ≤ j) : i*a≤j*a :=
  Int.mul_le_mul_of_nonneg_right ij ap

theorem gap_q_long (h : TwoGapShape a b r) : 5*a-r≤thetaMod a b r := by
  unfold thetaMod
  have e := product_bound (a:=a) (by have := h.a4; omega) h.b5
  omega

/-- Unshifted exact complement for S-[0,a-2]. Residue representatives
are explicit integers in [0,q), not an abstract count of covered cells. -/
theorem base_holes_exact (h : TwoGapShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    ¬BaseCovered a b r d ↔ BaseHole a b d := by
  have ha := h.a4
  have hb := h.b5
  have rr := h.r2
  have ra := h.ra
  have aq : 0<a := by omega
  let q := thetaMod a b r
  have qdef : q=b*a-r := rfl
  have qlong : 5*a-r≤q := gap_q_long h
  have qp : 0<q := by omega
  have dql : d<q := dq
  constructor
  · intro no
    by_contra nh
    apply no
    by_cases small : d<a+r
    · exact ⟨d,0,Or.inl ⟨d0,small⟩,le_rfl,by omega,by
        simpa [q] using Int.emod_eq_of_lt d0 dql⟩
    · by_cases second : d<2*a
      · have pos : 0≤(2*a-1)-d := by omega
        have th : (2*a-1)-d≤a-2 := by omega
        refine ⟨2*a-1,2*a-1-d,Or.inr ⟨2,by omega,by omega,rfl⟩,pos,th,?_⟩
        rw [show 2*a-1-(2*a-1-d)=d by ring,Int.emod_eq_of_lt d0 dq]
      · by_cases tail : d≥(b-1)*a
        · have b1 : (b-1)*a=b*a-a := by ring
          have hp : 0≤q-d := by omega
          have ht : q-d≤a-2 := by omega
          refine ⟨0,q-d,Or.inl ⟨by omega,by omega⟩,hp,ht,?_⟩
          change (0-(q-d))%q=d
          rw [show 0-(q-d)=d-q by ring,Int.emod_sub_cancel,Int.emod_eq_of_lt d0 dql]
        · let j := d/a
          let t := d%a
          have decomp : t+a*j=d := Int.emod_add_ediv d a
          have t0 : 0≤t := Int.emod_nonneg _ (by omega)
          have ta : t<a := Int.emod_lt_of_pos _ aq
          have dj : d=j*a+t := by rw [Int.mul_comm a j] at decomp; omega
          have j2 : 2≤j := by
            by_contra hsmall
            have e := product_bound (a:=a) (by omega : 0≤a) (show j≤1 by omega)
            simp only [Int.one_mul] at e
            omega
          have jb : j≤b-2 := by
            by_contra hbig
            have e := product_bound (a:=a) (by omega : 0≤a) (show b-1≤j by omega)
            omega
          have tn : t≠0 := by intro z; exact nh ⟨j,j2,jb,by omega⟩
          have expr : (j+1)*a-1-d=a-1-t := by rw [dj]; ring
          refine ⟨(j+1)*a-1,(j+1)*a-1-d,Or.inr ⟨j+1,by omega,by omega,rfl⟩,
            by rw [expr]; omega,by rw [expr]; omega,?_⟩
          rw [show (j+1)*a-1-((j+1)*a-1-d)=d by ring,Int.emod_eq_of_lt d0 dq]
  · rintro ⟨j,j2,jb,de⟩ ⟨s,t,hs,t0,ta,mod⟩
    have dmin : 2*a≤d := by rw [de]; exact product_bound (by omega) j2
    have dmax : d≤(b-2)*a := by rw [de]; exact product_bound (by omega) jb
    have dmax' : d≤b*a-2*a := by linarith only [dmax,show (b-2)*a=b*a-2*a by ring]
    have sb := label_bounds (theta_shape h) hs
    have pmin : -q<s-t := by omega
    have pmax : s-t<q := by omega
    rcases hs with ⟨s0,ss⟩|⟨j',j'2,j'b,se⟩
    · by_cases ht : 0≤s-t
      · have eq : (s-t)%q=s-t := Int.emod_eq_of_lt ht pmax
        change (s-t)%q=d at mod
        omega
      · have eq : (s-t)%q=s-t+q := by
          calc
            _ = (s-t+q)%q := Int.emod_eq_add_self_emod
            _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
        change (s-t)%q=d at mod
        omega
    · have lo := product_bound (a:=a) (by omega : 0≤a) j'2
      have pos : 0≤s-t := by omega
      have eq : (s-t)%q=s-t := Int.emod_eq_of_lt pos pmax
      change (s-t)%q=d at mod
      by_cases le : j'≤j
      · have e := product_bound (a:=a) (by omega : 0≤a) le
        omega
      · have e := product_bound (a:=a) (by omega : 0≤a) (show j≤j'-1 by omega)
        have e' : (j'-1)*a=j'*a-a := by ring
        omega

theorem shifted_gap_iff (_h : TwoGapShape a b r) (k d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    GapCovered a b r k d ↔ BaseCovered a b r ((d+k*a)%thetaMod a b r) := by
  let q := thetaMod a b r
  have dmod : d%q=d := Int.emod_eq_of_lt d0 dq
  have expr : (k+1)*a=k*a+a := by ring
  constructor
  · rintro ⟨s,x,hs,xl,xh,eq⟩
    refine ⟨s,x-k*a,hs,by omega,by omega,?_⟩
    change (s-x)%q=d at eq
    change (s-(x-k*a))%q=(d+k*a)%q
    rw [show s-(x-k*a)=(s-x)+k*a by ring,Int.add_emod,eq,←dmod,←Int.add_emod]
    rw [dmod]
  · rintro ⟨s,t,hs,t0,th,eq⟩
    refine ⟨s,k*a+t,hs,by omega,by omega,?_⟩
    change (s-t)%q=(d+k*a)%q at eq
    change (s-(k*a+t))%q=d
    rw [show s-(k*a+t)=(s-t)-k*a by ring,Int.sub_emod,eq,←Int.sub_emod,
      show d+k*a-k*a=d by ring,dmod]

theorem shifted_holes (h : TwoGapShape a b r) (k d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    ¬GapCovered a b r k d ↔
      ∃ j : Int,2≤j ∧ j≤b-2 ∧ ((j-k)*a)%thetaMod a b r=d := by
  let q := thetaMod a b r
  have qp : 0<q := modulus_pos (theta_shape h)
  have mod0 := Int.emod_nonneg (d+k*a) qp.ne'
  have modlt := Int.emod_lt_of_pos (d+k*a) qp
  have dmod : d%q=d := Int.emod_eq_of_lt d0 dq
  have bnd (j : Int) (j2 : 2≤j) (jb : j≤b-2) : 0≤j*a ∧ j*a<q := by
    have ha := h.a4; have rr := h.ra
    have a0 : 0≤a := by omega
    have lo := product_bound a0 j2
    have up := product_bound a0 jb
    have eq : (b-2)*a=b*a-2*a := by ring
    have qdef : q=b*a-r := rfl
    omega
  rw [shifted_gap_iff h k d d0 dq,base_holes_exact h _ mod0 modlt]
  constructor
  · rintro ⟨j,j2,jb,eq⟩
    refine ⟨j,j2,jb,?_⟩
    change (d+k*a)%q=j*a at eq
    change ((j-k)*a)%q=d
    rw [show (j-k)*a=j*a-k*a by ring,←eq,Int.sub_emod,Int.emod_emod,←Int.sub_emod,
      show d+k*a-k*a=d by ring,dmod]
  · rintro ⟨j,j2,jb,eq⟩
    refine ⟨j,j2,jb,?_⟩
    change ((j-k)*a)%q=d at eq
    rw [←eq,Int.emod_add_emod,show (j-k)*a+k*a=j*a by ring]
    exact Int.emod_eq_of_lt (bnd j j2 jb).1 (bnd j j2 jb).2

/-- Exactly the first gap's missing residues, unwrapped. -/
theorem first_gap_missing (h : TwoGapShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    ¬GapCovered a b r 2 d ↔ ∃ i : Int,0 ≤ i ∧ i ≤ b-4 ∧ d=i*a := by
  have ha := h.a4; have ra := h.ra
  have qi : thetaMod a b r=b*a-r := rfl
  have bounds (i : Int) (i0 : 0 ≤ i) (ib : i ≤ b-4) : 0 ≤ i*a ∧ i*a<thetaMod a b r := by
    have lo := product_bound (a:=a) (by omega) i0
    have up := product_bound (a:=a) (by omega) ib
    have e : (b-4)*a=b*a-4*a := by ring
    omega
  rw [shifted_holes h 2 d d0 dq]
  constructor
  · rintro ⟨j,j2,jb,e⟩
    have H := bounds (j-2) (by omega) (by omega)
    exact ⟨j-2,by omega,by omega,by simpa [Int.emod_eq_of_lt H.1 H.2] using e.symm⟩
  · rintro ⟨i,i0,ib,e⟩
    have H := bounds i i0 ib
    refine ⟨i+2,by omega,by omega,?_⟩
    rw [show i+2-2=i by ring,Int.emod_eq_of_lt H.1 H.2,←e]

/-- The second gap missing residues are the negatives of the very same
multiples, with normalized residue convention. -/
theorem second_gap_missing (h : TwoGapShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    ¬GapCovered a b r (b-2) d ↔
      ∃ i : Int,0 ≤ i ∧ i ≤ b-4 ∧ d=(-i*a)%thetaMod a b r := by
  rw [shifted_holes h (b-2) d d0 dq]
  constructor
  · rintro ⟨j,j2,jb,e⟩
    refine ⟨b-2-j,by omega,by omega,?_⟩
    rw [show -(b-2-j)*a=(j-(b-2))*a by ring,e]
  · rintro ⟨i,i0,ib,e⟩
    refine ⟨b-2-i,by omega,by omega,?_⟩
    rw [show (b-2-i-(b-2))*a=-i*a by ring,←e]

/-- The two exact long gaps complement all nonzero phases. This proves
the arithmetic selector interface only: no physical selector graph,
single-input isolation or routing is inferred here. -/
theorem two_gap_cover_iff (h : TwoGapShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    GapCovered a b r 2 d ∨ GapCovered a b r (b-2) d ↔ d≠0 := by
  have ha := h.a4; have ra := h.ra; have rr := h.r2
  let q := thetaMod a b r
  have qdef : q=b*a-r := rfl
  have qp : 0<q := modulus_pos (theta_shape h)
  constructor
  · intro hcov zero
    have n1 := (first_gap_missing h d d0 dq).2 ⟨0,le_rfl,by have := h.b5; omega,by simp [zero]⟩
    have n2 := (second_gap_missing h d d0 dq).2 ⟨0,le_rfl,by have := h.b5; omega,by simp [zero]⟩
    exact hcov.elim n1 n2
  · intro dn
    by_contra nh
    simp only [not_or] at nh
    obtain ⟨i,i0,ib,di⟩ := (first_gap_missing h d d0 dq).1 nh.1
    obtain ⟨j,j0,jb,dj⟩ := (second_gap_missing h d d0 dq).1 nh.2
    have jpos : 0<j := by
      by_contra no
      have e : j=0 := by omega
      rw [e] at dj
      simp at dj
      exact dn dj
    have ja : 0<j*a := Int.mul_pos jpos (by omega)
    have jlt : j*a<q := by
      have up := product_bound (a:=a) (by omega : 0≤a) jb
      have e : (b-4)*a=b*a-4*a := by ring
      omega
    have negmul : -j*a= -(j*a) := by ring
    have m : (-j*a)%q=q-j*a := by
      calc
        _=(-j*a+q)%q := Int.emod_eq_add_self_emod
        _=q-j*a := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring
    change d=(-j*a)%q at dj
    rw [m] at dj
    have E : (b-i-j)*a=r := by
      rw [Int.sub_mul,Int.sub_mul]
      omega
    by_cases z : b-i-j≤0
    · have e := product_bound (a:=a) (by omega : 0≤a) z
      simp at e
      omega
    · have e := product_bound (a:=a) (by omega : 0≤a) (show 1≤b-i-j by omega)
      simp at e
      omega

end ILR.G2Jan01.Strict

#print axioms ILR.G2Jan01.Strict.base_holes_exact
#print axioms ILR.G2Jan01.Strict.first_gap_missing
#print axioms ILR.G2Jan01.Strict.second_gap_missing
#print axioms ILR.G2Jan01.Strict.two_gap_cover_iff

