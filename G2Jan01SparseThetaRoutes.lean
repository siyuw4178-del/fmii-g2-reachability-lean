import G2Jan01SparseThetaPorts

/-! Complete physical route costs inside one theta. The system is the
literal finite graph already checked in the previous module. -/
namespace ILR.G2Jan01.Sparse

def thetaH (a b r : Nat) := max (a+1) (b+r)

def thetaRoot (h : NatThetaShape a b r) : Fin (thetaN a b r) :=
  ⟨0,by unfold thetaN; have := h.a2; have := h.b4; omega⟩

/-- A consecutive real run of one color, with exact count and endpoint. -/
theorem straight_trace (G : Graph N) (c : Bool) (u v : Fin N) (uv : u.val≤v.val)
    (arcs : ∀ x y : Fin N, u.val≤x.val → x.val<v.val → y.val=x.val+1 →
      edge G c x y=true) :
    ∃ p, Trace G u p v ∧ redCount p=(if c then v.val-u.val else 0) ∧
      blueCount p=(if c then 0 else v.val-u.val) := by
  have all : ∀ k : Nat, ∀ u v : Fin N, v.val-u.val=k → u.val≤v.val →
    (∀ x y : Fin N, u.val≤x.val → x.val<v.val → y.val=x.val+1 →
      edge G c x y=true) →
    ∃ p, Trace G u p v ∧ redCount p=(if c then k else 0) ∧
      blueCount p=(if c then 0 else k) := by
    intro k
    induction k with
    | zero =>
      intro x y eq xy _
      have e : x=y := Fin.ext (by omega)
      subst y
      exact ⟨[],Trace.nil _,by cases c <;> rfl,by cases c <;> rfl⟩
    | succ k ih =>
      intro x y eq xy conn
      let z : Fin N := ⟨x.val+1,by have := y.isLt; omega⟩
      have zval : z.val=x.val+1 := rfl
      have hz : z.val≤y.val := by omega
      obtain ⟨p,hp,rp,bp⟩ := ih z y (by omega) hz
         (fun a b ha hb hc => conn a b (by omega) hb hc)
      have first := conn x z (by omega) (by omega) zval
      refine ⟨(c,z)::p,Trace.cons first hp,?_,?_⟩
      · cases c <;> simp [redCount] at rp ⊢ <;> omega
      · cases c <;> simp [blueCount] at bp ⊢ <;> omega
  exact all (v.val-u.val) u v rfl uv arcs

theorem short_red_trace (u v : Fin (thetaN a b r))
    (uv : u.val≤v.val) (av : v.val≤a) :
    ∃ p, Trace (literalTheta a b r) u p v ∧ redCount p=v.val-u.val ∧ blueCount p=0 := by
  apply straight_trace (literalTheta a b r) true u v uv
  intro x y _ xv yx
  exact (literal_exact_red a b r x y).mpr (Or.inl ⟨by omega,yx⟩)

theorem tail_red_trace (u v : Fin (thetaN a b r))
    (uv : u.val≤v.val) (lu : a+b≤u.val) :
    ∃ p, Trace (literalTheta a b r) u p v ∧ redCount p=v.val-u.val ∧ blueCount p=0 := by
  apply straight_trace (literalTheta a b r) true u v uv
  intro x y ux xv yx
  have hy := y.isLt
  exact (literal_exact_red a b r x y).mpr (Or.inr
    ⟨by omega,Or.inl ⟨by omega,yx⟩⟩)

theorem inner_blue_trace (u v : Fin (thetaN a b r))
    (uv : u.val≤v.val) (lu : a+1≤u.val) (hv : v.val≤a+b) :
    ∃ p, Trace (literalTheta a b r) u p v ∧ redCount p=0 ∧ blueCount p=v.val-u.val := by
  apply straight_trace (literalTheta a b r) false u v uv
  intro x y hx xv yx
  exact (literal_exact_blue a b r x y).mpr (Or.inr (Or.inr ⟨by omega,by omega,yx⟩))

private theorem two_last_edges (h : NatThetaShape a b r) :
    ∀ (s f : Fin (thetaN a b r)), s.val=a → f.val=thetaN a b r-1 →
      (literalTheta a b r).blue s (thetaRoot h)=true ∧
      (literalTheta a b r).red f (thetaRoot h)=true := by
  intro s f hs hf
  have hr := h.r2
  have ha := h.a2
  have hb := h.b4
  constructor
  · exact (literal_exact_blue a b r s (thetaRoot h)).mpr (Or.inl ⟨hs,rfl⟩)
  · apply (literal_exact_red a b r f (thetaRoot h)).mpr
    have n : thetaN a b r=a+b+r-1 := rfl
    exact Or.inr ⟨by omega,Or.inr ⟨by omega,rfl⟩⟩

private theorem root_branch (h : NatThetaShape a b r) :
    ∀ u v : Fin (thetaN a b r), u.val=1 → v.val=a+1 →
      Trace (literalTheta a b r) (thetaRoot h) [(true,u),(false,v)] v := by
  intro u v hu hv
  have hr := h.a2
  have e1 : (literalTheta a b r).red (thetaRoot h) u=true :=
    (literal_exact_red a b r _ _).mpr (Or.inl ⟨by change 0<a; omega,hu⟩)
  have e2 : (literalTheta a b r).blue u v=true :=
    (literal_exact_blue a b r _ _).mpr (Or.inr (Or.inl ⟨hu,hv⟩))
  exact Trace.cons e1 (Trace.cons e2 (Trace.nil _))

/-- The red-only part of the short petal, with its actual blue final arc. -/
theorem theta_short_lap (h : NatThetaShape a b r) :
    ∃ p, Trace (literalTheta a b r) (thetaRoot h) p (thetaRoot h) ∧
      redCount p=a ∧ blueCount p=1 := by
  have hr := h.r2
  have hb := h.b4
  let v : Fin (thetaN a b r) := ⟨a,by unfold thetaN; omega⟩
  have vv : v.val=a := rfl
  have rr : (thetaRoot h).val=0 := rfl
  obtain ⟨p,hp,rp,bp⟩ := short_red_trace (thetaRoot h) v (by omega) (by omega)
  have e : (literalTheta a b r).blue v (thetaRoot h)=true :=
    (literal_exact_blue a b r _ _).mpr (Or.inl ⟨vv,rr⟩)
  refine ⟨p++[(false,thetaRoot h)],hp.append (Trace.cons e (Trace.nil _)),?_,?_⟩
  · simp [rp,redCount,vv,rr]
  · simp [bp,blueCount]

/-- All b blues are real physical edges following the shared first red. -/
theorem theta_last_blue (h : NatThetaShape a b r)
    (w : Fin (thetaN a b r)) (hw : a+1≤w.val) (up : w.val≤a+b) :
    ∃ p, Trace (literalTheta a b r) (thetaRoot h) p w ∧
      redCount p=1 ∧ blueCount p=w.val-a := by
  have hb := h.b4
  have hr := h.r2
  let v : Fin (thetaN a b r) := ⟨a+1,by unfold thetaN; omega⟩
  let u : Fin (thetaN a b r) := ⟨1,by unfold thetaN; omega⟩
  have vv : v.val=a+1 := rfl
  obtain ⟨p,hp,rp,bp⟩ := inner_blue_trace v w (by omega) (by omega) up
  have first := root_branch h u v rfl rfl
  refine ⟨[(true,u),(false,v)]++p, first.append hp,?_,?_⟩
  · simp [redCount,rp]
  · simp [blueCount,bp,vv] <;> omega

/-- The complete red suffix of the long petal, never an abstract counter. -/
theorem theta_tail_home (h : NatThetaShape a b r) (u : Fin (thetaN a b r))
    (hu : a+b≤u.val) :
    ∃ p, Trace (literalTheta a b r) u p (thetaRoot h) ∧
      redCount p=thetaN a b r-u.val ∧ blueCount p=0 := by
  have hr := h.r2
  have hb := h.b4
  have ha := h.a2
  have nn : thetaN a b r=a+b+r-1 := rfl
  have uw := u.isLt
  let v : Fin (thetaN a b r) := ⟨thetaN a b r-1,by omega⟩
  have vv : v.val=thetaN a b r-1 := rfl
  obtain ⟨p,hp,rp,bp⟩ := tail_red_trace u v (by omega) hu
  have last : (literalTheta a b r).red v (thetaRoot h)=true :=
    (literal_exact_red a b r _ _).mpr (Or.inr ⟨by omega,Or.inr ⟨by omega,rfl⟩⟩)
  refine ⟨p++[(true,thetaRoot h)],hp.append (Trace.cons last (Trace.nil _)),?_,?_⟩
  · simp [redCount,rp,vv] <;> omega
  · simp [blueCount,bp]

theorem theta_long_lap (h : NatThetaShape a b r) :
    ∃ p, Trace (literalTheta a b r) (thetaRoot h) p (thetaRoot h) ∧
      redCount p=r ∧ blueCount p=b := by
  have hr := h.r2
  have hb := h.b4
  let v : Fin (thetaN a b r) := ⟨a+b,by unfold thetaN; omega⟩
  have vv : v.val=a+b := rfl
  obtain ⟨p,hp,rp,bp⟩ := theta_last_blue h v (by omega) (by omega)
  obtain ⟨s,hs,rs,bs⟩ := theta_tail_home h v (by omega)
  refine ⟨p++s,hp.append hs,?_,?_⟩
  · simp only [redCount_append,rp,rs,vv,thetaN]
    omega
  · simp only [blueCount_append,bp,bs,vv]
    omega

/-- Every real vertex has a root prefix of length at most the longer lap. -/
theorem theta_from_root (h : NatThetaShape a b r) (v : Fin (thetaN a b r)) :
    ∃ p, Trace (literalTheta a b r) (thetaRoot h) p v ∧ p.length≤thetaH a b r := by
  have hb := h.b4
  have hr := h.r2
  have nn : thetaN a b r=a+b+r-1 := rfl
  have vl := v.isLt
  have rr : (thetaRoot h).val=0 := rfl
  by_cases short : v.val≤a
  · obtain ⟨p,hp,rp,bp⟩ := short_red_trace (thetaRoot h) v (by omega) short
    have len := counts_length p
    have ma : a+1≤thetaH a b r := Nat.le_max_left _ _
    exact ⟨p,hp,by omega⟩
  · by_cases inner : v.val≤a+b
    · obtain ⟨p,hp,rp,bp⟩ := theta_last_blue h v (by omega) inner
      have len := counts_length p
      have mb : b+r≤thetaH a b r := Nat.le_max_right _ _
      exact ⟨p,hp,by omega⟩
    · let w : Fin (thetaN a b r) := ⟨a+b,by omega⟩
      have ww : w.val=a+b := rfl
      obtain ⟨p,hp,rp,bp⟩ := theta_last_blue h w (by omega) (by omega)
      obtain ⟨s,hs,rs,bs⟩ := tail_red_trace w v (by omega) (by omega)
      have len1 := counts_length p
      have len2 := counts_length s
      have mb : b+r≤thetaH a b r := Nat.le_max_right _ _
      exact ⟨p++s,hp.append hs,by rw [List.length_append]; omega⟩

/-- Every real vertex has an actual suffix back to the base of the same fee. -/
theorem theta_to_root (h : NatThetaShape a b r) (v : Fin (thetaN a b r)) :
    ∃ p, Trace (literalTheta a b r) v p (thetaRoot h) ∧ p.length≤thetaH a b r := by
  have hb := h.b4
  have hr := h.r2
  have nn : thetaN a b r=a+b+r-1 := rfl
  by_cases short : v.val≤a
  · let w : Fin (thetaN a b r) := ⟨a,by omega⟩
    have ww : w.val=a := rfl
    obtain ⟨p,hp,rp,bp⟩ := short_red_trace v w (by omega) (by omega)
    have e : (literalTheta a b r).blue w (thetaRoot h)=true :=
      (literal_exact_blue a b r _ _).mpr (Or.inl ⟨ww,rfl⟩)
    have len := counts_length p
    have ma : a+1≤thetaH a b r := Nat.le_max_left _ _
    exact ⟨p++[(false,thetaRoot h)],hp.append (Trace.cons e (Trace.nil _)),
      by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
  · by_cases inner : v.val≤a+b
    · let w : Fin (thetaN a b r) := ⟨a+b,by omega⟩
      have ww : w.val=a+b := rfl
      obtain ⟨p,hp,rp,bp⟩ := inner_blue_trace v w (by omega) (by omega) (by omega)
      obtain ⟨s,hs,rs,bs⟩ := theta_tail_home h w (by omega)
      have len1 := counts_length p
      have len2 := counts_length s
      have mb : b+r≤thetaH a b r := Nat.le_max_right _ _
      exact ⟨p++s,hp.append hs,by rw [List.length_append]; omega⟩
    · obtain ⟨p,hp,rp,bp⟩ := theta_tail_home h v (by omega)
      have len := counts_length p
      have mb : b+r≤thetaH a b r := Nat.le_max_right _ _
      exact ⟨p,hp,by omega⟩

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.straight_trace
#print axioms ILR.G2Jan01.Sparse.theta_short_lap
#print axioms ILR.G2Jan01.Sparse.theta_long_lap
#print axioms ILR.G2Jan01.Sparse.theta_from_root
#print axioms ILR.G2Jan01.Sparse.theta_to_root
