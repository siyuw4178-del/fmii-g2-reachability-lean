import G2Jan01StrictPhysicalHV

namespace ILR.G2Jan01.Strict
open _root_.G2Jan01.Sparse

def NewLabel (a b r y : Int) : Prop :=
  (0≤y ∧ y≤a+1) ∨ (2*a-r≤y ∧ y≤2*a-1) ∨
  ∃ k : Int,3 ≤ k ∧ k≤b-1 ∧ y=k*a-r

def NewCore (a b r d : Int) : Prop :=
  ∃ y x : Int,NewLabel a b r y ∧ 1≤x ∧ x≤a-1 ∧ (y-x)%thetaMod a b r=d

def NewBasePort (a x : Int) : Prop :=
  x=(-1) ∨ (1≤x ∧ x≤a-1) ∨ x=a+1

def NewBaseCovered (a b r d : Int) : Prop :=
  ∃ y x : Int,NewLabel a b r y ∧ NewBasePort a x ∧ (y-x)%thetaMod a b r=d

def NewPort (a r j x : Int) : Prop :=
  j*a-r-1≤x ∧ x≤(j+1)*a-r+1 ∧ x≠j*a-r ∧ x≠(j+1)*a-r

def NewCovered (a b r j d : Int) : Prop :=
  ∃ y x : Int,NewLabel a b r y ∧ NewPort a r j x ∧ (y-x)%thetaMod a b r=d

theorem new_label_bounds (h : HVShape a b r) {y : Int} (hy : NewLabel a b r y) :
    0≤y ∧ y≤thetaMod a b r-a := by
  have bnd := gap_q_long (hv_two_gap h)
  have ha := h.twoR; have rr := h.r3
  rcases hy with ⟨lo,hi⟩|⟨lo,hi⟩|⟨j,j3,jb,e⟩
  · omega
  · omega
  · have qdef : thetaMod a b r=b*a-r := rfl
    have lo := product_bound (a:=a) (by omega : 0≤a) j3
    have up := product_bound (a:=a) (by omega : 0≤a) jb
    have E : (b-1)*a=b*a-a := by ring
    omega

theorem core_new_missing (h : HVShape a b r) (d : Int) (d0 : 0≤d)
    (dq : d<thetaMod a b r) :
    ¬NewCore a b r d ↔ ∃ j : Int,3 ≤ j ∧ j≤b-1 ∧ d=j*a-r := by
  have ha := h.twoR; have rr := h.r3; have hb := h.b6
  let q := thetaMod a b r
  have qdef : q=b*a-r := rfl
  have long : 5*a-r≤q := gap_q_long (hv_two_gap h)
  have dql : d<q := dq
  constructor
  · intro no
    by_contra nh
    apply no
    by_cases low : d≤a
    · refine ⟨d+1,1,Or.inl ⟨by omega,by omega⟩,le_rfl,by omega,?_⟩
      rw [show d+1-1=d by ring,Int.emod_eq_of_lt d0 dq]
    · by_cases mid : d≤2*a-2
      · refine ⟨2*a-1,2*a-1-d,Or.inr (Or.inl ⟨by omega,le_rfl⟩),by omega,by omega,?_⟩
        rw [show 2*a-1-(2*a-1-d)=d by ring,Int.emod_eq_of_lt d0 dq]
      · by_cases tail : q-a<d
        · refine ⟨0,q-d,Or.inl ⟨le_rfl,by omega⟩,by omega,by omega,?_⟩
          change (0-(q-d))%q=d
          rw [show 0-(q-d)=d-q by ring,Int.emod_sub_cancel,Int.emod_eq_of_lt d0 dql]
        · let j := (d+r)/a
          let t := (d+r)%a
          have e : t+a*j=d+r := Int.emod_add_ediv (d+r) a
          have t0 : 0≤t := Int.emod_nonneg _ (by omega)
          have ta : t<a := Int.emod_lt_of_pos _ (by omega)
          have dcalc : d=j*a-r+t := by rw [Int.mul_comm a j] at e; omega
          have j2 : 2 ≤ j := by
            by_contra hn
            have ee := product_bound (a:=a) (by omega) (show j≤1 by omega)
            simp only [Int.one_mul] at ee
            omega
          have jb : j≤b-1 := by
            by_contra hn
            have ee := product_bound (a:=a) (by omega) (show b ≤ j by omega)
            omega
          have tn : t≠0 := by
            intro e0
            have j3 : 3 ≤ j := by
              by_contra hn
              have ej : j=2 := by omega
              rw [ej,e0] at dcalc
              omega
            exact nh ⟨j,j3,jb,by omega⟩
          have jb2 : j≤b-2 := by
            by_contra nh
            have ej : j=b-1 := by omega
            have ef : (b-1)*a=b*a-a := by ring
            rw [ej,ef] at dcalc
            omega
          have ex : (j+1)*a-r-d=a-t := by rw [dcalc]; ring
          refine ⟨(j+1)*a-r,(j+1)*a-r-d,Or.inr (Or.inr ⟨j+1,by omega,by omega,rfl⟩),
             by rw [ex];omega,by rw [ex];omega,?_⟩
          rw [show (j+1)*a-r-((j+1)*a-r-d)=d by ring,Int.emod_eq_of_lt d0 dq]
  · rintro ⟨j,j3,jb,de⟩ ⟨y,x,lab,x1,xa,em⟩
    have dlo : 3*a-r≤d := by rw [de]; have z:=product_bound (a:=a) (by omega : 0≤a) j3; omega
    have dhi : d≤q-a := by
      rw [de]
      have up := product_bound (a:=a) (by omega : 0≤a) jb
      have e : (b-1)*a=b*a-a := by ring
      omega
    have yb := new_label_bounds h lab
    have posmax : y-x<q := by omega
    have ylow : -q<y-x := by omega
    change (y-x)%q=d at em
    rcases lab with ⟨_,hi⟩|⟨_,hi⟩|⟨i,i3,ib,eq⟩
    · by_cases pos : 0≤y-x
      · have e : (y-x)%q=y-x := Int.emod_eq_of_lt pos posmax
        omega
      · have e : (y-x)%q=y-x+q := by
          calc
            _=(y-x+q)%q := Int.emod_eq_add_self_emod
            _=_ := Int.emod_eq_of_lt (by omega) (by omega)
        omega
    · by_cases pos : 0≤y-x
      · have e : (y-x)%q=y-x := Int.emod_eq_of_lt pos posmax
        omega
      · have e : (y-x)%q=y-x+q := by
          calc
            _=(y-x+q)%q := Int.emod_eq_add_self_emod
            _=_ := Int.emod_eq_of_lt (by omega) (by omega)
        omega
    · have low := product_bound (a:=a) (by omega : 0≤a) i3
      have pos : 0≤y-x := by omega
      have e : (y-x)%q=y-x := Int.emod_eq_of_lt pos posmax
      by_cases many : i ≤ j
      · have hle := product_bound (a:=a) (by omega : 0≤a) many
        omega
      · have hle := product_bound (a:=a) (by omega : 0≤a) (show j ≤ i-1 by omega)
        have f : (i-1)*a=i*a-a := by ring
        omega

/-- Adding the two endpoint shifts -1 and a+1 eliminates exactly the last
hole g_(b-1), leaving precisely the other isolated-grid hole points. -/
theorem new_base_missing (h : HVShape a b r) (d : Int) (d0 : 0≤d)
    (dq : d<thetaMod a b r) :
    ¬NewBaseCovered a b r d ↔ ∃ j : Int,3 ≤ j ∧ j≤b-2 ∧ d=j*a-r := by
  let q := thetaMod a b r
  have ha := h.twoR; have rr := h.r3; have hb := h.b6
  have qdef : q=b*a-r := rfl
  have long : 5*a-r≤q := gap_q_long (hv_two_gap h)
  have dql : d<q := dq
  have qpos : 0<q := by omega
  constructor
  · intro no
    have nc : ¬NewCore a b r d := by
      rintro ⟨y,x,lab,x1,xa,e⟩
      exact no ⟨y,x,lab,Or.inr (Or.inl ⟨x1,xa⟩),e⟩
    obtain ⟨j,j3,jb,eq⟩ := (core_new_missing h d d0 dq).1 nc
    refine ⟨j,j3,?_ ,eq⟩
    by_contra n
    have ej : j=b-1 := by omega
    have ef : (b-1)*a=b*a-a := by ring
    rw [ej,ef] at eq
    apply no
    refine ⟨1,a+1,Or.inl ⟨by omega,by omega⟩,Or.inr (Or.inr rfl),?_⟩
    change (1-(a+1))%q=d
    rw [show 1-(a+1)=(-a) by ring]
    calc
      _=(-a+q)%q := Int.emod_eq_add_self_emod
      _=d := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rintro ⟨j,j3,jb,eq⟩ ⟨y,x,lab,port,em⟩
    have dlo : 3*a-r≤d := by
      rw [eq]
      have e:=product_bound (a:=a) (by omega : 0≤a) j3
      omega
    have dhi : d≤q-2*a := by
      rw [eq]
      have e:=product_bound (a:=a) (by omega : 0≤a) jb
      have ef : (b-2)*a=b*a-2*a := by ring
      omega
    have yb := new_label_bounds h lab
    rcases port with e|⟨x1,xa⟩|e
    · subst x
      have ee : (y-(-1))%q=y+1 := by
        rw [show y-(-1)=y+1 by ring]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      change (y-(-1))%q=d at em
      rcases lab with ⟨_,hi⟩|⟨_,hi⟩|⟨l,l3,lb,yl⟩
      · omega
      · omega
      · by_cases ll : l ≤ j-1
        · have z := product_bound (a:=a) (by omega : 0≤a) ll
          have f : (j-1)*a=j*a-a := by ring
          omega
        · have z := product_bound (a:=a) (by omega : 0≤a) (show j ≤ l by omega)
          omega
    · exact (core_new_missing h d d0 dq).2 ⟨j,j3,by omega,eq⟩ ⟨y,x,lab,x1,xa,em⟩
    · subst x
      change (y-(a+1))%q=d at em
      by_cases pos : 0≤y-(a+1)
      · have e : (y-(a+1))%q=y-(a+1) := Int.emod_eq_of_lt pos (by omega)
        rcases lab with ⟨_,hi⟩|⟨_,hi⟩|⟨l,l3,lb,yl⟩
        · omega
        · omega
        · by_cases ll : l ≤ j+1
          · have z := product_bound (a:=a) (by omega : 0≤a) ll
            have f : (j+1)*a=j*a+a := by ring
            omega
          · have z := product_bound (a:=a) (by omega : 0≤a) (show j+2 ≤ l by omega)
            have f : (j+2)*a=j*a+2*a := by ring
            omega
      · have e : (y-(a+1))%q=y-(a+1)+q := by
          calc
            _=(y-(a+1)+q)%q := Int.emod_eq_add_self_emod
            _=_ := Int.emod_eq_of_lt (by omega) (by omega)
        omega

theorem port_translate (ap : 0<a) (j x : Int) :
    NewPort a r j x ↔ NewBasePort a (x-(j*a-r)) := by
  unfold NewPort NewBasePort
  have e : (j+1)*a=j*a+a := by ring
  omega

theorem new_shift_iff (h : HVShape a b r) (j d : Int) (d0 : 0≤d)
    (dq : d<thetaMod a b r) :
    NewCovered a b r j d ↔ NewBaseCovered a b r ((d+(j*a-r))%thetaMod a b r) := by
  let q := thetaMod a b r
  let g := j*a-r
  have dmod : d%q=d := Int.emod_eq_of_lt d0 dq
  constructor
  · rintro ⟨y,x,lab,hx,e⟩
    refine ⟨y,x-g,lab,(port_translate (by have := h.r3; have := h.twoR; omega) j x).1 hx,?_⟩
    change (y-x)%q=d at e
    change (y-(x-g))%q=(d+g)%q
    rw [show y-(x-g)=(y-x)+g by ring,Int.add_emod,e,←dmod,←Int.add_emod,dmod]
  · rintro ⟨y,x,lab,hx,e⟩
    refine ⟨y,g+x,lab,(port_translate (by have := h.r3; have := h.twoR; omega) j (g+x)).2 (by simpa [g] using hx),?_⟩
    change (y-x)%q=(d+g)%q at e
    change (y-(g+x))%q=d
    rw [show y-(g+x)=(y-x)-g by ring,Int.sub_emod,e,←Int.sub_emod,
      show d+g-g=d by ring,dmod]

theorem new_shift_missing (h : HVShape a b r) (j d : Int) (d0 : 0≤d)
    (dq : d<thetaMod a b r) :
    ¬NewCovered a b r j d ↔ ∃ k : Int,3 ≤ k ∧ k≤b-2 ∧ d=((k-j)*a)%thetaMod a b r := by
  let q := thetaMod a b r
  let g := j*a-r
  have qp : 0<q := modulus_pos (theta_shape (hv_two_gap h))
  have dm : d%q=d := Int.emod_eq_of_lt d0 dq
  have m0 := Int.emod_nonneg (d+g) qp.ne'
  have mq := Int.emod_lt_of_pos (d+g) qp
  have bd (k : Int) (k3 : 3 ≤ k) (kb : k≤b-2) : 0 ≤ k*a-r ∧ k*a-r<q := by
    have e := new_label_bounds h (Or.inr (Or.inr ⟨k,k3,by omega,rfl⟩))
    have ha := h.twoR; have rr := h.r3
    exact ⟨e.1,by omega⟩
  rw [new_shift_iff h j d d0 dq,new_base_missing h _ m0 mq]
  constructor
  · rintro ⟨k,k3,kb,e⟩
    refine ⟨k,k3,kb,?_⟩
    change (d+g)%q=k*a-r at e
    change d=((k-j)*a)%q
    have E : (k-j)*a=k*a-r-g := by unfold g; ring
    rw [E,←e,Int.sub_emod,Int.emod_emod,←Int.sub_emod,
      show d+g-g=d by ring,dm]
  · rintro ⟨k,k3,kb,e⟩
    refine ⟨k,k3,kb,?_⟩
    change d=((k-j)*a)%q at e
    rw [e,Int.emod_add_emod]
    have E : (k-j)*a+(j*a-r)=k*a-r := by ring
    rw [E]
    exact Int.emod_eq_of_lt (bd k k3 kb).1 (bd k k3 kb).2

/-- Exact new two-gap nonzero coverage, for the shifted injection-theta
label set. It is a residue theorem, not a claim that a whole global
graph has already been assembled. -/
theorem new_two_gap_cover (h : HVShape a b r) (d : Int) (d0 : 0≤d)
    (dq : d<thetaMod a b r) :
    NewCovered a b r 3 d ∨ NewCovered a b r (b-2) d ↔ d≠0 := by
  let q := thetaMod a b r
  have qdef : q=b*a-r := rfl
  have ha := h.twoR; have rr := h.r3; have hb := h.b6
  have bound (i : Int) (i0 : 0 ≤ i) (ib : i ≤ b-5) : 0 ≤ i*a ∧ i*a<q := by
    have l := product_bound (a:=a) (by omega : 0≤a) i0
    have u := product_bound (a:=a) (by omega : 0≤a) ib
    have f : (b-5)*a=b*a-5*a := by ring
    omega
  constructor
  · intro yes zero
    have n1 := (new_shift_missing h 3 d d0 dq).2 ⟨3,le_rfl,by omega,by simp [zero]⟩
    have n2 := (new_shift_missing h (b-2) d d0 dq).2 ⟨b-2,by omega,le_rfl,by simp [zero]⟩
    exact yes.elim n1 n2
  · intro dn
    by_contra nh
    simp only [not_or] at nh
    obtain ⟨k,k3,kb,e⟩ := (new_shift_missing h 3 d d0 dq).1 nh.1
    obtain ⟨l,l3,lb,f⟩ := (new_shift_missing h (b-2) d d0 dq).1 nh.2
    let i := k-3
    let j := b-2-l
    have i0 : 0 ≤ i := by dsimp[i]; omega
    have ib : i ≤ b-5 := by dsimp[i]; omega
    have j0 : 0 ≤ j := by dsimp[j]; omega
    have jb : j≤b-5 := by dsimp[j]; omega
    have bi := bound i i0 ib
    have bj := bound j j0 jb
    change d=(i*a)%q at e
    rw [Int.emod_eq_of_lt bi.1 bi.2] at e
    have E : (l-(b-2))*a= -(j*a) := by unfold j; ring
    change d=((l-(b-2))*a)%q at f
    rw [E] at f
    have jp : 0<j*a := by
      by_contra no
      have z : j*a=0 := by omega
      rw [z] at f
      simp at f
      exact dn f
    have J : (-(j*a))%q=q-j*a := by
      calc
        _=(-j*a+q)%q := by rw [show -(j*a)=-j*a by ring]; exact Int.emod_eq_add_self_emod
        _=q-j*a := by
          have e : -j*a= -(j*a) := by ring
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [J] at f
    have det : (b-i-j)*a=r := by rw [Int.sub_mul,Int.sub_mul]; omega
    by_cases z : b-i-j≤0
    · have ee := product_bound (a:=a) (by omega : 0≤a) z
      simp at ee
      omega
    · have ee := product_bound (a:=a) (by omega : 0≤a) (show 1≤b-i-j by omega)
      simp at ee
      omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.core_new_missing
#print axioms ILR.G2Jan01.Strict.new_base_missing
#print axioms ILR.G2Jan01.Strict.new_shift_missing
#print axioms ILR.G2Jan01.Strict.new_two_gap_cover

