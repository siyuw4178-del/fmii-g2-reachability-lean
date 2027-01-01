import G2Jan01SparseThetaGraph

/-!
The exact phase-label realization on the sparse true theta's physical states.
The two classes of selected input columns use one canonical state per port
label: red at the isolated phases and at the large-arc end, blue at t.
No virtual input edge is counted in the state degree.
-/
namespace ILR.G2Jan01.Sparse

open _root_.G2Jan01.Sparse

private theorem intTheta (h : NatThetaShape a b r) : ThetaShape a b r :=
  ⟨by have := h.a2; omega,by have := h.b4; omega,by have := h.r2; omega,by have := h.ra; omega⟩

theorem phase_short_piece (h : NatThetaShape a b r) (v : Nat) (vr : v≤a) :
    phaseLabel a b r v = (a:Int)-v := by
  have rp := h.r2
  have e : thetaLabel a b r ((a:Int)-v) := Or.inl ⟨by omega,by omega⟩
  have bd := label_bounds (intTheta h) e
  simp only [phaseLabel,rawLabel,vr,if_true]
  exact Int.emod_eq_of_lt bd.1 bd.2

theorem phase_isolated_middle (h : NatThetaShape a b r) (v : Nat)
    (vlo : a+1≤v) (vhi : v≤a+b-2) :
    phaseLabel a b r v = ((v:Int)-a+1)*a-1 := by
  have e : thetaLabel a b r (((v:Int)-a+1)*a-1) :=
    Or.inr ⟨(v:Int)-a+1,by omega,by omega,rfl⟩
  have bd := label_bounds (intTheta h) e
  simp only [phaseLabel,rawLabel,show ¬v≤a by omega,if_false,show v≤a+b by omega,if_true]
  exact Int.emod_eq_of_lt bd.1 bd.2

theorem phase_penultimate_blue (h : NatThetaShape a b r) :
    phaseLabel a b r (a+b-1) = (r:Int)-1 := by
  have b4 := h.b4
  have r2 := h.r2
  have t : ((a+b-1:Nat):Int)=(a:Int)+b-1 := by omega
  have e : thetaLabel a b r ((r:Int)-1) := Or.inl ⟨by omega,by omega⟩
  have bd := label_bounds (intTheta h) e
  simp only [phaseLabel,rawLabel,show ¬a+b-1≤a by omega,if_false,
    show a+b-1≤a+b by omega,if_true]
  rw [t,show (a:Int)+b-1-a+1=(b:Int) by omega]
  have k : (b:Int)*a-1=((r:Int)-1)+thetaMod a b r := by unfold thetaMod; omega
  rw [k,←Int.emod_eq_add_self_emod,Int.emod_eq_of_lt bd.1 bd.2]

theorem phase_final_blue_and_red_tail (h : NatThetaShape a b r) (j : Nat) (jmax : j≤r-2) :
    phaseLabel a b r (a+b+j) = (a:Int)+r-1-j := by
  have b4 := h.b4
  have r2 := h.r2
  have e : thetaLabel a b r ((a:Int)+r-1-j) := Or.inl ⟨by omega,by omega⟩
  have bd := label_bounds (intTheta h) e
  have outer : ¬a+b+j≤a := by omega
  simp only [phaseLabel,rawLabel,outer,if_false]
  by_cases base : j=0
  · subst j
    simp only [Nat.add_zero,Nat.le_refl,if_true,Int.ofNat_add,Int.ofNat_zero,Int.sub_zero]
    have k : ((a:Int)+b-a+1)*a-1=((a:Int)+r-1)+thetaMod a b r := by
      rw [show (a:Int)+b-a+1=(b:Int)+1 by omega]
      simp only [thetaMod,Int.add_mul,Int.one_mul]
      omega
    rw [k,←Int.emod_eq_add_self_emod]
    exact Int.emod_eq_of_lt (by simpa using bd.1) (by simpa using bd.2)
  · simp only [show ¬a+b+j≤a+b by omega,if_false,Int.ofNat_add]
    have k : ((b:Int)+1)*a-1-(((a:Int)+b+j)-((a:Int)+b))=
        ((a:Int)+r-1-j)+thetaMod a b r := by
      simp only [thetaMod,Int.add_mul,Int.one_mul]
      omega
    rw [k,←Int.emod_eq_add_self_emod,Int.emod_eq_of_lt bd.1 bd.2]

/-- The previously arithmetic S has exactly the phase labels occurring on
this real Fin state graph, including wrapped tail phases with repetitions. -/
theorem real_phase_set (h : NatThetaShape a b r) (y : Int) :
    (∃ v : Fin (thetaN a b r), phaseLabel a b r v.val=y) ↔ thetaLabel a b r y := by
  have b4 := h.b4
  have r2 := h.r2
  constructor
  · rintro ⟨v,vy⟩
    subst y
    have vr : v.val<a+b+r-1 := v.isLt
    by_cases piece1 : v.val≤a
    · rw [phase_short_piece h v.val piece1]
      exact Or.inl ⟨by omega,by omega⟩
    · by_cases middle : v.val≤a+b-2
      · rw [phase_isolated_middle h v.val (by omega) middle]
        exact Or.inr ⟨(v.val:Int)-a+1,by omega,by omega,rfl⟩
      · by_cases next : v.val=a+b-1
        · rw [next,phase_penultimate_blue h]
          exact Or.inl ⟨by omega,by omega⟩
        · let j := v.val-(a+b)
          have eq : v.val=a+b+j := by dsimp [j]; omega
          have jl : j≤r-2 := by dsimp [j]; omega
          rw [eq,phase_final_blue_and_red_tail h j jl]
          exact Or.inl ⟨by omega,by omega⟩
  · intro label
    rcases label with ⟨lo,hi⟩ | ⟨k,k2,kb,eq⟩
    · by_cases sr : y≤(a:Int)
      · let v : Nat := ((a:Int)-y).toNat
        have vv : (v:Int)=(a:Int)-y := Int.toNat_of_nonneg (by omega)
        refine ⟨⟨v,by unfold thetaN; omega⟩,?_⟩
        change phaseLabel a b r v=y
        rw [phase_short_piece h v (by omega)]
        omega
      · let j : Nat := ((a:Int)+r-1-y).toNat
        have jj : (j:Int)=(a:Int)+r-1-y := Int.toNat_of_nonneg (by omega)
        have jl : j≤r-2 := by omega
        refine ⟨⟨a+b+j,by unfold thetaN; omega⟩,?_⟩
        change phaseLabel a b r (a+b+j)=y
        rw [phase_final_blue_and_red_tail h j jl]
        omega
    · let v : Nat := ((a:Int)+k-1).toNat
      have va : (v:Int)=(a:Int)+k-1 := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨v,by unfold thetaN; omega⟩,?_⟩
      change phaseLabel a b r v=y
      rw [phase_isolated_middle h v (by omega) (by omega),show (v:Int)-a+1=k by omega,eq]

def thetaEntry (a b r : Nat) : InputSupport (thetaN a b r) :=
  ⟨fun v => decide ((a+1≤v.val ∧ v.val≤a+b-2) ∨ v.val=a+b),
    fun v => decide (v.val=1)⟩

/-- Selected actual red port states have one-to-one shifted phase labels
indexed by the announced red boundary. -/
theorem red_ports_exact (h : NatThetaShape a b r) (x : Int) :
    (∃ v : Fin (thetaN a b r), (thetaEntry a b r).red v=true ∧
      phaseLabel a b r v.val+1=x) ↔ redBoundary a b r x := by
  have b4 := h.b4
  have r2 := h.r2
  constructor
  · rintro ⟨v,hit,eq⟩
    have h' : (a+1≤v.val ∧ v.val≤a+b-2) ∨ v.val=a+b := by simpa [thetaEntry] using hit
    rcases h' with ⟨vlo,vhi⟩ | he
    · rw [phase_isolated_middle h v.val vlo vhi] at eq
      exact Or.inr ⟨(v.val:Int)-a+1,by omega,by omega,by omega⟩
    · rw [he,←Nat.add_zero (a+b),phase_final_blue_and_red_tail h 0 (by omega)] at eq
      exact Or.inl (by omega)
  · intro xh
    rcases xh with yes | ⟨k,k2,kb,eq⟩
    · refine ⟨⟨a+b,by unfold thetaN; omega⟩, by simp [thetaEntry],?_⟩
      change phaseLabel a b r (a+b)+1=x
      rw [←Nat.add_zero (a+b),phase_final_blue_and_red_tail h 0 (by omega)]
      omega
    · let v : Nat := ((a:Int)+k-1).toNat
      have va : (v:Int)=(a:Int)+k-1 := Int.toNat_of_nonneg (by omega)
      have vlo : a+1≤v := by omega
      have vhi : v≤a+b-2 := by omega
      refine ⟨⟨v,by unfold thetaN; omega⟩, by simp [thetaEntry,vlo,vhi],?_⟩
      change phaseLabel a b r v+1=x
      rw [phase_isolated_middle h v vlo vhi,show (v:Int)-a+1=k by omega]
      omega

theorem blue_port_exact (h : NatThetaShape a b r) (x : Int) :
    (∃ v : Fin (thetaN a b r), (thetaEntry a b r).blue v = true ∧
      (phaseLabel a b r v.val-a) % thetaMod a b r=x) ↔ x=thetaMod a b r-1 := by
  have ha := h.a2
  have hb := h.b4
  have hr := h.r2
  constructor
  · rintro ⟨v,hv,eq⟩
    have ei : v.val=1 := by simpa [thetaEntry] using hv
    rw [ei,phase_short_piece h 1 (by omega)] at eq
    exact eq.symm.trans (blue_boundary_source (intTheta h)).2
  · intro he
    refine ⟨⟨1,by unfold thetaN; omega⟩,by simp [thetaEntry],?_⟩
    change (phaseLabel a b r 1-a) % thetaMod a b r=x
    rw [phase_short_piece h 1 (by omega),he]
    exact (blue_boundary_source (intTheta h)).2


theorem red_port_unique (h : NatThetaShape a b r) {v w : Fin (thetaN a b r)}
    (hv : (thetaEntry a b r).red v = true) (hw : (thetaEntry a b r).red w = true)
    (same : phaseLabel a b r v.val=phaseLabel a b r w.val) : v=w := by
  have h' : (a+1≤v.val ∧ v.val≤a+b-2) ∨ v.val=a+b := by simpa [thetaEntry] using hv
  have h'' : (a+1≤w.val ∧ w.val≤a+b-2) ∨ w.val=a+b := by simpa [thetaEntry] using hw
  have ha := h.a2
  have hr := h.ra
  apply Fin.ext
  rcases h' with ⟨vlo,vhi⟩ | ve <;> rcases h'' with ⟨wlo,whi⟩ | we
  · rw [phase_isolated_middle h v.val vlo vhi,phase_isolated_middle h w.val wlo whi] at same
    have eq : ((v.val:Int)-a+1)*(a:Int)=((w.val:Int)-a+1)*(a:Int) := by omega
    have er := Int.eq_of_mul_eq_mul_right (show (a:Int)≠0 by omega) eq
    omega
  · rw [phase_isolated_middle h v.val vlo vhi,we,←Nat.add_zero (a+b),
      phase_final_blue_and_red_tail h 0 (by omega)] at same
    have ge := Int.mul_le_mul_of_nonneg_right (show (2:Int)≤(v.val:Int)-a+1 by omega)
      (show (0:Int)≤a by omega)
    omega
  · rw [phase_isolated_middle h w.val wlo whi,ve,←Nat.add_zero (a+b),
      phase_final_blue_and_red_tail h 0 (by omega)] at same
    have ge := Int.mul_le_mul_of_nonneg_right (show (2:Int)≤(w.val:Int)-a+1 by omega)
      (show (0:Int)≤a by omega)
    omega
  · omega

/-- Induct over actual colored arcs; no independent reassignment of a phase
at intermediate vertices is allowed. -/
theorem physical_trace_phase (h : NatThetaShape a b r) {u w : Fin (thetaN a b r)}
    {p : List (Step (thetaN a b r))} (tr : Trace (literalTheta a b r) u p w) :
    phaseLabel a b r w.val =
       (phaseLabel a b r u.val+(a:Int)*(blueCount p)-redCount p) % thetaMod a b r := by
  induction tr with
  | nil v => simp [phaseLabel,redCount,blueCount]
  | @cons u v w c p edge tail ih =>
    rw [ih,physical_phase_change h edge]
    rw [show
      (phaseLabel a b r u.val+colorWeight a c) % thetaMod a b r+
        (a:Int)*(blueCount p)-redCount p =
      (phaseLabel a b r u.val+colorWeight a c) % thetaMod a b r+
        ((a:Int)*(blueCount p)-redCount p) by omega,Int.emod_add_emod]
    congr 1
    cases c <;> simp [colorWeight,redCount,blueCount,Int.ofNat_add,Int.mul_add] <;> omega

/-- At any cell (not only in the saturated window), the true theta has no
endpoint if its total input-inclusive phase is zero. The full state
endpoint set here is the old Boolean ILR.inputSet, not a residue proxy. -/
theorem physical_zero_phase_empty (h : NatThetaShape a b r) (i j : Nat)
    (zero : ((a:Int)*j-i) % thetaMod a b r=0)
    (w : Fin (thetaN a b r)) :
    inputSet (literalTheta a b r) (thetaEntry a b r) i j w=false := by
  cases hw : inputSet (literalTheta a b r) (thetaEntry a b r) i j w
  · rfl
  · exfalso
    obtain ⟨c,u,p,hit,tr,hr,hb⟩ :=
      (inputSet_iff_physical_trace (literalTheta a b r) (thetaEntry a b r) i j w).mp hw
    let q := thetaMod a b r
    let x := (phaseLabel a b r u.val-colorWeight a c) % q
    have xBound : thetaBoundary a b r x := by
      cases c
      · have hey : (thetaEntry a b r).blue u=true := hit
        refine Or.inr (?_ : x=q-1)
        exact (blue_port_exact h x).mp ⟨u,hey,rfl⟩
      · have hey : (thetaEntry a b r).red u=true := hit
        have sh := (red_ports_exact h (phaseLabel a b r u.val+1)).mp ⟨u,hey,rfl⟩
        have ins : thetaBoundary a b r (phaseLabel a b r u.val+1) := Or.inl sh
        have bound := boundary_bounds (intTheta h) ins
        change thetaBoundary a b r ((phaseLabel a b r u.val-(-1:Int)) % q)
        rw [show phaseLabel a b r u.val-(-1:Int)=phaseLabel a b r u.val+1 by omega,
          Int.emod_eq_of_lt bound.1 bound.2]
        exact ins
    have formula : ((a:Int)*j-i) =
        ((a:Int)*blueCount p-redCount p)+colorWeight a c := by
      cases c <;>
        simp [totalRed,totalBlue,colorWeight] at hr hb ⊢ <;>
        rw [←hr,←hb] <;> simp [Int.ofNat_add,Int.mul_add] <;> omega
    have phase : phaseLabel a b r w.val = x := by
      rw [physical_trace_phase h tr]
      have eq : phaseLabel a b r u.val+(a:Int)*blueCount p-redCount p =
          (phaseLabel a b r u.val-colorWeight a c)+((a:Int)*j-i) := by omega
      rw [eq,Int.add_emod,zero,Int.add_zero,Int.emod_emod]
    have W := (real_phase_set h x).mp ⟨w,phase⟩
    exact boundary_disjoint (intTheta h) xBound W

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.real_phase_set
#print axioms ILR.G2Jan01.Sparse.red_ports_exact
#print axioms ILR.G2Jan01.Sparse.blue_port_exact

#print axioms ILR.G2Jan01.Sparse.red_port_unique
#print axioms ILR.G2Jan01.Sparse.physical_trace_phase
#print axioms ILR.G2Jan01.Sparse.physical_zero_phase_empty
