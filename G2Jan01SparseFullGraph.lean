import G2Jan01SparseClockMask

/-! The full disconnected state graph from sparse W1 §3: one real clock,
one real finite mask, a finite stack of literal theta modules, and optional
isolated paid padding. Every non-clock state gets its own one-step red
channel. Neither the padding nor those channels enter the clock. -/
namespace ILR.G2Jan01.Sparse

open _root_.G2Jan01.Sparse

structure ThetaSpec where
  a : Nat
  b : Nat
  r : Nat
  shape : NatThetaShape a b r

def ThetaSpec.q (S : ThetaSpec) : Nat := S.a*S.b-S.r
def ThetaSpec.slope (S : ThetaSpec) : Nat := S.a-1

def ThetaSpec.component (S : ThetaSpec) : Component :=
  ⟨thetaN S.a S.b S.r,literalTheta S.a S.b S.r,thetaEntry S.a S.b S.r⟩

theorem spec_q_pos (S : ThetaSpec) : 0<S.q := by
  have a2 := S.shape.a2
  have b4 := S.shape.b4
  have ra := S.shape.ra
  have ab := Nat.mul_le_mul_left S.a (show 1≤S.b by omega)
  simp only [Nat.mul_one] at ab
  unfold ThetaSpec.q
  omega

theorem spec_q_cast (S : ThetaSpec) : (S.q:Int)=thetaMod S.a S.b S.r := by
  have b4 := S.shape.b4
  have ra := S.shape.ra
  have ab := Nat.mul_le_mul_left S.a (show 1≤S.b by omega)
  simp only [Nat.mul_one] at ab
  have eq : S.q+S.r=S.a*S.b := Nat.sub_add_cancel (by omega)
  have z := congrArg Int.ofNat eq
  simp only [Int.ofNat_add,Int.ofNat_mul] at z
  unfold thetaMod
  rw [Int.mul_comm (S.b:Int) (S.a:Int)]
  omega

def emptyInput (n : Nat) : InputSupport n := ⟨fun _ => false,fun _ => false⟩

def paidPad (pad : Nat) : Component :=
  ⟨pad,⟨fun _ _ => false,fun _ _ => false⟩,emptyInput pad⟩

def nonclock (As : List ThetaSpec) (T pad : Nat) : Component :=
  joinComponents (finiteMask T) (joinComponents
    (appendComponents (As.map ThetaSpec.component)) (paidPad pad))

def sparseGraph (As : List ThetaSpec) (T pad : Nat) : Graph (3+(nonclock As T pad).size) :=
  joinGraph clockGraph (nonclock As T pad).graph

def pointInput (v : Fin n) : InputSupport n :=
  ⟨single v,fun _ => false⟩

def sparseInputs (As : List ThetaSpec) (T pad : Nat) :
    Inputs (3+(nonclock As T pad).size) ((nonclock As T pad).size+1) :=
  let B := nonclock As T pad
  Fin.cases (joinInput clockInput B.input)
    (fun w => joinInput (emptyInput 3) (pointInput w))

theorem sparse_exact_size (As : List ThetaSpec) (T pad : Nat) :
    3+(nonclock As T pad).size =
      3+2*T+(As.map (fun S => S.a+S.b+S.r-1)).sum+pad := by
  simp [nonclock,joinComponents,finiteMask,paidPad,appended_budget,
    ThetaSpec.component,thetaN,List.map_map,Nat.add_assoc,Function.comp_def]

theorem spec_late_empty (S : ThetaSpec) (j d : Nat) (d2 : d≤2)
    (late : 4*thetaH S.a S.b S.r+8<j) :
    NoHit S.component (j+d) j ↔ (S.q:Int) ∣ (S.slope:Int)*j-d := by
  have castS : (S.slope:Int)=(S.a:Int)-1 := by
    have := S.shape.a2
    unfold ThetaSpec.slope
    omega
  have eq : ((S.a:Int)*j-((j+d:Nat):Int))=(S.slope:Int)*j-d := by
    rw [castS,Int.ofNat_add,Int.sub_mul,Int.one_mul]
    omega
  have hit := theta_late_nonzero_iff S.shape j d d2 late
  change (∀ w, inputSet (literalTheta S.a S.b S.r) (thetaEntry S.a S.b S.r) (j+d) j w=false) ↔ _
  rw [spec_q_cast,←eq]
  constructor
  · intro no
    apply Int.dvd_of_emod_eq_zero
    by_cases hz : ((S.a:Int)*j-((j+d:Nat):Int))%thetaMod S.a S.b S.r=0
    · exact hz
    · obtain ⟨w,hw⟩ := hit.mpr hz
      simp [no w] at hw
  · intro h w
    exact physical_zero_phase_empty S.shape _ _ (Int.emod_eq_zero_of_dvd h) w

theorem nonclock_at_late_line (As : List ThetaSpec) (T pad j d : Nat)
    (d2 : d≤2) (jT : T<j)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T) :
    NoHit (nonclock As T pad) (j+d) j ↔
      ∀ S∈As, (S.q:Int) ∣ (S.slope:Int)*j-d := by
  unfold nonclock
  rw [joined_empty_exact,joined_empty_exact,appended_empty_exact]
  have noMask : NoHit (finiteMask T) (j+d) j := mask_late_empty _ _ _ (by omega)
  have noPad : NoHit (paidPad pad) (j+d) j :=
    input_no_seed _ _ (fun _=>rfl) (fun _=>rfl) _ _
  constructor
  · rintro ⟨_,parts,_⟩ S hs
    have mh : S.component∈As.map ThetaSpec.component := List.mem_map.mpr ⟨S,hs,rfl⟩
    exact (spec_late_empty S j d d2 (by have := budget S hs; omega)).mp (parts _ mh)
  · intro all
    refine ⟨noMask,?_,noPad⟩
    intro C hc
    obtain ⟨S,hs,e⟩ := List.mem_map.mp hc
    subst C
    exact (spec_late_empty S j d d2 (by have := budget S hs; omega)).mpr (all S hs)

theorem nonclock_early_competitor (As : List ThetaSpec) (T pad j : Nat)
    (j0 : 0<j) (jT : j≤T) : ¬NoHit (nonclock As T pad) j j := by
  intro h
  have noMask : NoHit (finiteMask T) j j := ((joined_empty_exact _ _ j j).mp h).1
  obtain ⟨v,hv⟩ := mask_early_hit T j j0 jT
  have zz : inputSet (maskGraph T) (maskInput T) j j v=false := noMask v
  simp [zz] at hv

/-- In the real union, a main-channel clock singleton is equivalent to the
exact clock line and complete absence of any real non-clock endpoint. -/
theorem clock_main_point_iff (B : Component) (v : Fin 3) (i j : Nat) :
    IsPoint (inputSet (joinGraph clockGraph B.graph) (joinInput clockInput B.input) i j)
      (v.castAdd B.size) ↔ clockPattern v i j ∧ NoHit B i j := by
  constructor
  · intro point
    have p := point.hit
    rw [joined_input_left_exact] at p
    refine ⟨(clock_input_exact i j v).mp p,?_⟩
    intro w
    have pt := point (w.natAdd 3)
    rw [joined_input_right_exact] at pt
    have ne : (w.natAdd 3)≠(v.castAdd B.size) := by
      intro e
      have eq := congrArg Fin.val e
      simp at eq
      have := v.isLt
      omega
    simpa [single,ne] using pt
  · rintro ⟨pat,no⟩ w
    rcases fin_join_cases w with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [joined_input_left_exact]
      have equiv : u.castAdd B.size=v.castAdd B.size ↔ u=v := by
        constructor
        · intro e; exact Fin.ext (congrArg (fun z : Fin (3+B.size) => z.val) e)
        · intro e; rw [e]
      by_cases s : u=v
      · subst u
        simpa [single] using (clock_input_exact i j v).mpr pat
      · cases e : inputSet clockGraph clockInput i j u
        · have ne := fun q => s (equiv.mp q)
          simpa [single] using ne
        · have upat := (clock_input_exact i j u).mp e
          unfold clockPattern at pat upat
          exact False.elim (s (Fin.ext (by omega)))
    · rw [joined_input_right_exact,no u]
      have ne : u.natAdd 3≠v.castAdd B.size := by
        intro e
        have eq := congrArg Fin.val e
        simp at eq
        have := v.isLt
        omega
      simp [single,ne]

theorem private_never_clock (B : Component) (w : Fin B.size) (v : Fin 3) (i j : Nat) :
    inputSet (joinGraph clockGraph B.graph) (joinInput (emptyInput 3) (pointInput w)) i j
      (v.castAdd B.size)=false := by
  rw [joined_input_left_exact]
  exact input_no_seed _ _ (fun _=>rfl) (fun _=>rfl) _ _ _

theorem private_one_step (B : Component) (w : Fin B.size) :
    IsPoint (inputSet (joinGraph clockGraph B.graph)
      (joinInput (emptyInput 3) (pointInput w)) 1 0) (w.natAdd 3) := by
  intro v
  rcases fin_join_cases v with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · rw [joined_input_left_exact]
    have ne : z.castAdd B.size≠w.natAdd 3 := by
      intro e
      have eq := congrArg Fin.val e
      simp at eq
      have := z.isLt
      omega
    change false=single (w.natAdd 3) (z.castAdd B.size)
    simp [single,ne]
  · rw [joined_input_right_exact]
    have equiv : z.natAdd 3=w.natAdd 3 ↔ z=w := by
      constructor
      · intro e; apply Fin.ext; have eq := congrArg Fin.val e; simp at eq; omega
      · intro e; rw [e]
    change single w z=single (w.natAdd 3) (z.natAdd 3)
    simp [single,equiv]

end ILR.G2Jan01.Sparse
#print axioms ILR.G2Jan01.Sparse.sparse_exact_size
#print axioms ILR.G2Jan01.Sparse.nonclock_at_late_line
#print axioms ILR.G2Jan01.Sparse.nonclock_early_competitor
#print axioms ILR.G2Jan01.Sparse.clock_main_point_iff
#print axioms ILR.G2Jan01.Sparse.private_never_clock
#print axioms ILR.G2Jan01.Sparse.private_one_step
