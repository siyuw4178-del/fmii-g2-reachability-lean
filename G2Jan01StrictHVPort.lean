import G2Jan01StrictTwoGap

namespace ILR.G2Jan01.Strict
open _root_.G2Jan01.Sparse

/-- Sufficient explicit shape for the two-arm horizontal/vertical port
contract. Parity is irrelevant to the residue calculation itself. -/
structure HVShape (a b r : Int) : Prop where
  b6 : 6≤b
  r3 : 3≤r
  twoR : 2*r≤a

theorem hv_two_gap (h : HVShape a b r) : TwoGapShape a b r :=
  ⟨by have := h.r3; have := h.twoR; omega,by have := h.b6; omega,
   by have := h.r3; omega,by have := h.r3; have := h.twoR; omega⟩

def RotLabel (a b r y : Int) : Prop :=
  (-a≤y ∧ y<r) ∨ ∃ j : Int,1≤j ∧ j≤b-2 ∧ y=j*a-1

def HorizontalPort (a x : Int) : Prop :=
  a-2≤x ∧ x≤2*a ∧ x≠a-1 ∧ x≠2*a-1

def VerticalPort (a b r x : Int) : Prop :=
  ∃ j : Int,1≤j ∧ j≤b-2 ∧ j≠2 ∧ j≠b-3 ∧ x=j*a-r

def HVPort (a b r x : Int) : Prop :=
  HorizontalPort a x ∨ VerticalPort a b r x

def HVCovered (a b r d : Int) : Prop :=
  ∃ y x : Int,RotLabel a b r y ∧ HVPort a b r x ∧ (y-x)%thetaMod a b r=d

theorem rotated_label_iff (y : Int) :
    RotLabel a b r y ↔ thetaLabel a b r (y+a) := by
  constructor
  · rintro (⟨lo,hi⟩|⟨j,j1,jb,eq⟩)
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨j+1,by omega,by omega,by rw [eq]; ring⟩
  · rintro (⟨lo,hi⟩|⟨j,j2,jb,eq⟩)
    · exact Or.inl ⟨by omega,by omega⟩
    · refine Or.inr ⟨j-1,by omega,by omega,?_⟩
      have e : (j-1)*a=j*a-a := by ring
      omega

theorem horizontal_shift_forbidden (h : HVShape a b r) {x : Int} (hx : HorizontalPort a x) :
    0≤x+a ∧ x+a<thetaMod a b r ∧ ¬thetaLabel a b r (x+a) := by
  have hh := hv_two_gap h
  have ha := hh.a4; have ra := hh.ra
  have qlong := gap_q_long hh
  obtain ⟨lo,hi,ne1,ne2⟩ := hx
  refine ⟨by omega,by omega,?_⟩
  rintro (⟨_,too⟩|⟨j,j2,jb,eq⟩)
  · omega
  · by_cases j3 : j≤3
    · have eqj : j=2∨j=3 := by omega
      rcases eqj with e|e
      · rw [e] at eq
        omega
      · rw [e] at eq
        omega
    · have z := product_bound (a:=a) (by omega : 0≤a) (show 4≤j by omega)
      omega

theorem vertical_shift_forbidden (h : HVShape a b r) {x : Int} (hx : VerticalPort a b r x) :
    0≤x+a ∧ x+a<thetaMod a b r ∧ ¬thetaLabel a b r (x+a) := by
  have hh := hv_two_gap h
  have ha := hh.a4; have rr := h.r3; have ra := h.twoR
  obtain ⟨s,s1,sb,_,_,eq⟩ := hx
  have lo := product_bound (a:=a) (by omega : 0≤a) s1
  simp only [Int.one_mul] at lo
  have hi := product_bound (a:=a) (by omega : 0≤a) sb
  have expr : (b-2)*a=b*a-2*a := by ring
  have qdef : thetaMod a b r=b*a-r := rfl
  refine ⟨by omega,by omega,?_⟩
  rintro (⟨_,too⟩|⟨j,j2,jb,lab⟩)
  · omega
  · have E : (s+1-j)*a=r-1 := by
      rw [Int.sub_mul,Int.add_mul,Int.one_mul]
      omega
    by_cases z : s+1-j≤0
    · have e := product_bound (a:=a) (by omega : 0≤a) z
      simp at e
      omega
    · have e := product_bound (a:=a) (by omega : 0≤a) (show 1≤s+1-j by omega)
      simp at e
      omega

theorem ports_shift_forbidden (h : HVShape a b r) {x : Int} (hx : HVPort a b r x) :
    0≤x+a ∧ x+a<thetaMod a b r ∧ ¬thetaLabel a b r (x+a) :=
  hx.elim (horizontal_shift_forbidden h) (vertical_shift_forbidden h)

theorem residue_zero_exact {q y x : Int} (hy0 : 0≤y) (hyq : y<q)
    (hx0 : 0≤x) (hxq : x<q) (e : (y-x)%q=0) : y=x := by
  by_cases pos : 0≤y-x
  · have r : (y-x)%q=y-x := Int.emod_eq_of_lt pos (by omega)
    omega
  · have r : (y-x)%q=y-x+q := by
      calc
        _=(y-x+q)%q := Int.emod_eq_add_self_emod
        _=_ := Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- These are not just literal holes in a finite list: no allowed port
phase is congruent to any occupied label modulo the real theta determinant. -/
theorem hv_ports_disjoint_mod (h : HVShape a b r) {y x : Int}
    (hy : RotLabel a b r y) (hx : HVPort a b r x) :
    (y-x)%thetaMod a b r≠0 := by
  intro e
  have a' := (rotated_label_iff y).1 hy
  have b' := label_bounds (theta_shape (hv_two_gap h)) a'
  have c' := ports_shift_forbidden h hx
  have z : ((y+a)-(x+a))%thetaMod a b r=0 := by
    rw [show y+a-(x+a)=y-x by ring,e]
  have eq := residue_zero_exact b'.1 b'.2 c'.1 c'.2.1 z
  exact c'.2.2 (eq ▸ a')

theorem first_gap_subset_horizontal {d : Int} (g : GapCovered a b r 2 d) : HVCovered a b r d := by
  obtain ⟨y,x,lab,lo,hi,e⟩ := g
  refine ⟨y-a,x-a,(rotated_label_iff _).2 (by simpa using lab),Or.inl ?_,?_⟩
  · refine ⟨by omega,by omega,by omega,by omega⟩
  · rw [show y-a-(x-a)=y-x by ring,e]

/-- On any positive missing multiple i*a, one of two actual permitted
vertical stations reaches an occupied base label -a or 0. -/
theorem vertical_station_exists (h : HVShape a b r) {i : Int} (i1 : 1 ≤ i) (ib : i ≤ b-4) :
    ∃ s : Int,1≤s ∧ s≤b-2 ∧ s≠2 ∧ s≠b-3 ∧ (i+s=b-1∨i+s=b) := by
  have hb := h.b6
  by_cases one : i=1
  · exact ⟨b-2,by omega,by omega,by omega,by omega,Or.inl (by omega)⟩
  · by_cases skip : b-1-i=b-3
    · exact ⟨b-i,by omega,by omega,by omega,by omega,Or.inr (by omega)⟩
    · exact ⟨b-1-i,by omega,by omega,by omega,skip,Or.inl (by omega)⟩

theorem missing_multiple_covered (h : HVShape a b r) {d i : Int}
    (i1 : 1 ≤ i) (ib : i ≤ b-4) (eq : d=i*a)
    (d0 : 0≤d) (dq : d<thetaMod a b r) : HVCovered a b r d := by
  obtain ⟨s,s1,sb,ne1,ne2,which⟩ := vertical_station_exists h i1 ib
  have ha := h.twoR; have hr := h.r3
  let x := s*a-r
  have port : HVPort a b r x := Or.inr ⟨s,s1,sb,ne1,ne2,rfl⟩
  rcases which with e|e
  · refine ⟨-a,x,Or.inl ⟨le_rfl,by omega⟩,port,?_⟩
    have calcEq : -a-x=d-thetaMod a b r := by
      unfold x thetaMod
      rw [eq]
      linear_combination -(congrArg (fun z:Int=>z*a) e)
    rw [calcEq,Int.emod_sub_cancel,Int.emod_eq_of_lt d0 dq]
  · refine ⟨0,x,Or.inl ⟨by omega,by omega⟩,port,?_⟩
    have calcEq : 0-x=d-thetaMod a b r := by
      unfold x thetaMod
      rw [eq]
      linear_combination -(congrArg (fun z:Int=>z*a) e)
    rw [calcEq,Int.emod_sub_cancel,Int.emod_eq_of_lt d0 dq]

/-- Sparse-topology horizontal/vertical port arithmetic, every nonzero
residue and only nonzero residues. This does not yet assert existence of
the physical selector/rail, all-state isolation or the graph budget. -/
theorem horizontal_vertical_cover_iff (h : HVShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    HVCovered a b r d ↔ d≠0 := by
  constructor
  · rintro ⟨y,x,hy,hx,e⟩ zero
    exact hv_ports_disjoint_mod h hy hx (e.trans zero)
  · intro nz
    by_cases g : GapCovered a b r 2 d
    · exact first_gap_subset_horizontal g
    · obtain ⟨i,i0,ib,e⟩ := (first_gap_missing (hv_two_gap h) d d0 dq).1 g
      have i1 : 1 ≤ i := by
        by_contra no
        have zi : i=0 := by omega
        simp [zi] at e
        exact nz e
      exact missing_multiple_covered h i1 ib e d0 dq

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.rotated_label_iff
#print axioms ILR.G2Jan01.Strict.hv_ports_disjoint_mod
#print axioms ILR.G2Jan01.Strict.vertical_station_exists
#print axioms ILR.G2Jan01.Strict.horizontal_vertical_cover_iff

