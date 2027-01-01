import G2Jan01StrictNewThetaGaps

namespace ILR.G2Jan01.Strict
open _root_.G2Jan01.Sparse

def FullGapPort (a r j x : Int) : Prop :=
  j*a-r+1≤x ∧ x≤(j+1)*a-r-1

def FullGapCovered (a b r j d : Int) : Prop :=
  ∃ y x : Int,NewLabel a b r y ∧ FullGapPort a r j x ∧ (y-x)%thetaMod a b r=d

def ExtraPort (a b r d : Int) : Prop :=
  ∃ y : Int,NewLabel a b r y ∧ (y-(thetaMod a b r-a+1))%thetaMod a b r=d

theorem full_port_translate (j x : Int) :
    FullGapPort a r j x ↔ 1≤x-(j*a-r) ∧ x-(j*a-r)≤a-1 := by
  unfold FullGapPort
  have e : (j+1)*a=j*a+a := by ring
  omega

theorem full_gap_shift (j d : Int) (d0 : 0≤d) (dq : d<thetaMod a b r) :
    FullGapCovered a b r j d ↔ NewCore a b r ((d+(j*a-r))%thetaMod a b r) := by
  let q := thetaMod a b r
  let g := j*a-r
  have dm : d%q=d := Int.emod_eq_of_lt d0 dq
  constructor
  · rintro ⟨y,x,lab,h,e⟩
    obtain ⟨lo,hi⟩ := (full_port_translate j x).1 h
    refine ⟨y,x-g,lab,lo,hi,?_⟩
    change (y-x)%q=d at e
    change (y-(x-g))%q=(d+g)%q
    rw [show y-(x-g)=(y-x)+g by ring,Int.add_emod,e,←dm,←Int.add_emod,dm]
  · rintro ⟨y,x,lab,lo,hi,e⟩
    refine ⟨y,g+x,lab,(full_port_translate j (g+x)).2 (by simpa [g] using And.intro lo hi),?_⟩
    change (y-x)%q=(d+g)%q at e
    change (y-(g+x))%q=d
    rw [show y-(g+x)=(y-x)-g by ring,Int.sub_emod,e,←Int.sub_emod,
      show d+g-g=d by ring,dm]

theorem full_gap_missing (h : HVShape a b r) (j d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    ¬FullGapCovered a b r j d ↔ ∃ k : Int,3≤k ∧ k≤b-1 ∧ d=((k-j)*a)%thetaMod a b r := by
  let q := thetaMod a b r
  let g := j*a-r
  have qp : 0<q := modulus_pos (theta_shape (hv_two_gap h))
  have dm : d%q=d := Int.emod_eq_of_lt d0 dq
  have m0 := Int.emod_nonneg (d+g) qp.ne'
  have mq := Int.emod_lt_of_pos (d+g) qp
  have bd (k : Int) (k3 : 3≤k) (kb : k≤b-1) : 0≤k*a-r ∧ k*a-r<q := by
    have e := new_label_bounds h (Or.inr (Or.inr ⟨k,k3,kb,rfl⟩))
    have ha := h.twoR; have rr := h.r3
    exact ⟨e.1,by omega⟩
  rw [full_gap_shift j d d0 dq,core_new_missing h _ m0 mq]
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
    rw [e,Int.emod_add_emod,show (k-j)*a+(j*a-r)=k*a-r by ring]
    exact Int.emod_eq_of_lt (bd k k3 kb).1 (bd k k3 kb).2

theorem full_gap_port_safe (h : HVShape a b r) (j x : Int) (j3 : 3≤j) (jb : j≤b-2)
    (port : FullGapPort a r j x) :
    0≤x ∧ x<thetaMod a b r ∧ ¬NewLabel a b r x := by
  have hr := h.r3; have ha := h.twoR
  have lo := product_bound (a:=a) (by omega : 0≤a) j3
  have hi := product_bound (a:=a) (by omega : 0≤a) jb
  have e1 : (j+1)*a=j*a+a := by ring
  have e2 : (b-2)*a=b*a-2*a := by ring
  have qdef : thetaMod a b r=b*a-r := rfl
  obtain ⟨x1,x2⟩ := port
  refine ⟨by omega,by omega,?_⟩
  rintro (⟨_,h⟩|⟨_,h⟩|⟨k,k3,kb,e⟩)
  · omega
  · omega
  · by_cases small : k≤j
    · have l := product_bound (a:=a) (by omega : 0≤a) small
      omega
    · have l := product_bound (a:=a) (by omega : 0≤a) (show j+1≤k by omega)
      omega

theorem extra_safe (h : HVShape a b r) : ¬ExtraPort a b r 0 := by
  rintro ⟨y,lab,e⟩
  have bd := new_label_bounds h lab
  have ha := h.twoR; have hr := h.r3
  have long := gap_q_long (hv_two_gap h)
  have qpos : 0<thetaMod a b r := by omega
  let q := thetaMod a b r
  have x0 : 0≤q-a+1 := by omega
  have xq : q-a+1<q := by omega
  have yq : y<q := by omega
  change (y-(q-a+1))%q=0 at e
  have z := residue_zero_exact bd.1 yq x0 xq e
  omega

theorem extra_covers_a (h : HVShape a b r) : ExtraPort a b r a := by
  have hr := h.r3;have ha := h.twoR
  have long := gap_q_long (hv_two_gap h)
  let q := thetaMod a b r
  have ap : 0≤a := by omega
  have aq : a<q := by omega
  refine ⟨1,Or.inl ⟨by omega,by omega⟩,?_⟩
  change (1-(q-a+1))%q=a
  rw [show 1-(q-a+1)=a-q by ring,Int.emod_sub_cancel,Int.emod_eq_of_lt ap aq]

/-- New compact ladder's two full gaps may both miss the extra residue a.
The third real target phase q-a+1 fills precisely this potentially
remaining nonzero gap, while zero remains impossible. -/
theorem full_gaps_with_extra_cover (h : HVShape a b r) (d : Int)
    (d0 : 0≤d) (dq : d<thetaMod a b r) :
    FullGapCovered a b r 3 d ∨ FullGapCovered a b r (b-2) d ∨ ExtraPort a b r d ↔ d≠0 := by
  classical
  let q := thetaMod a b r
  have qdef : q=b*a-r := rfl
  have ha := h.twoR; have hr := h.r3; have hb := h.b6
  have bnd (i : Int) (i0 : 0 ≤ i) (ib : i ≤ b-4) : 0 ≤ i*a ∧ i*a<q := by
    have l := product_bound (a:=a) (by omega : 0≤a) i0
    have u := product_bound (a:=a) (by omega : 0≤a) ib
    have f : (b-4)*a=b*a-4*a := by ring
    omega
  constructor
  · intro yes zero
    have n1 := (full_gap_missing h 3 d d0 dq).2 ⟨3,le_rfl,by omega,by simp [zero]⟩
    have n2 := (full_gap_missing h (b-2) d d0 dq).2 ⟨b-2,by omega,by omega,by simp [zero]⟩
    exact yes.elim n1 (fun h=>h.elim n2 (fun e=>extra_safe ‹HVShape a b r› (zero ▸ e)))
  · intro dn
    by_contra no
    simp only [not_or] at no
    have na : d≠a := by
      intro e
      apply no.2.2
      rw [e]
      exact extra_covers_a h
    obtain ⟨k,k3,kb,e⟩ := (full_gap_missing h 3 d d0 dq).1 no.1
    obtain ⟨l,l3,lb,f⟩ := (full_gap_missing h (b-2) d d0 dq).1 no.2.1
    let i := k-3
    have bi := bnd i (by dsimp[i];omega) (by dsimp[i];omega)
    change d=(i*a)%q at e
    rw [Int.emod_eq_of_lt bi.1 bi.2] at e
    by_cases top : l=b-1
    · rw [show (l-(b-2))*a=a by rw [top];ring] at f
      have ba := bnd 1 (by omega) (by omega)
      simp only [Int.one_mul] at ba
      exact na (f.trans (Int.emod_eq_of_lt ba.1 ba.2))
    · let j := b-2-l
      have bj := bnd j (by dsimp[j];omega) (by dsimp[j];omega)
      have E : (l-(b-2))*a= -(j*a) := by unfold j;ring
      change d=((l-(b-2))*a)%q at f
      rw [E] at f
      have jp0 : 0<j := by
        have jo : 0≤j := by dsimp[j];omega
        by_contra n
        have z : j=0 := by omega
        rw [z] at f
        simp at f
        exact dn f
      have jp : 0<j*a := Int.mul_pos jp0 (by omega)
      have J : (-(j*a))%q=q-j*a := by
        calc
          _=(-(j*a)+q)%q := Int.emod_eq_add_self_emod
          _=q-j*a := by rw [Int.emod_eq_of_lt (by omega) (by omega)];omega
      rw [J] at f
      have det : (b-i-j)*a=r := by rw [Int.sub_mul,Int.sub_mul];omega
      by_cases z : b-i-j≤0
      · have ee := product_bound (a:=a) (by omega : 0≤a) z
        simp at ee
        omega
      · have ee := product_bound (a:=a) (by omega : 0≤a) (show 1≤b-i-j by omega)
        simp at ee
        omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.full_gap_missing
#print axioms ILR.G2Jan01.Strict.full_gap_port_safe
#print axioms ILR.G2Jan01.Strict.extra_covers_a
#print axioms ILR.G2Jan01.Strict.full_gaps_with_extra_cover

