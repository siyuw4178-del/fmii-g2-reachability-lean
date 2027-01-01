import G2Jan01StrictInjectThetaLate
import G2Jan01StrictNewFullGapExtras
import G2Jan01StrictBridgeTrace

namespace ILR.G2Jan01.Strict
open Sparse _root_.G2Jan01.Sparse

/-- Literal paid phase after the real BLUE bridge from selector endpoint
to the revised theta. The selector count does not include that bridge. -/
def paidPhase (S : InjectThetaSpec) (entry : Fin S.N) (X Y : Nat)
    (l : List (Step n)) : Int :=
  (S.sigma entry+(S.a:Int)*((Y:Int)-blueCount l-1)-((X:Int)-redCount l))%S.Q

def actualGapAllowed (S : InjectThetaSpec) (x : Int) : Prop :=
  FullGapPort S.a S.r 3 x ∨ FullGapPort S.a S.r ((S.b:Int)-2) x ∨ x=S.Q-S.a+1

theorem paid_phase_difference (q F D y : Int) (y0 : 0≤y) (yq : y<q) :
    y=(F+D)%q ↔ (y-F%q)%q=D%q := by
  constructor
  · intro e
    rw [e,Int.sub_emod]
    simp only [Int.emod_emod]
    rw [←Int.sub_emod,show F+D-F=D by ring]
  · intro e
    calc
      y=y%q := (Int.emod_eq_of_lt y0 yq).symm
      _=((y-F%q)+(F%q))%q := by congr 1; ring
      _=((y-F%q)%q+(F%q)%q)%q := Int.add_emod .. 
      _=(D%q+F%q)%q := by rw [e,Int.emod_emod]
      _=(D+F)%q := (Int.add_emod ..).symm
      _=(F+D)%q := by rw [add_comm]

theorem allowed_gap_labels (S : InjectThetaSpec) (d : Int) (d0 : 0≤d) (dq : d<S.Q) :
    (∃ x y,actualGapAllowed S x ∧ NewLabel S.a S.b S.r y ∧ (y-x)%S.Q=d) ↔ d≠0 := by
  rw [←full_gaps_with_extra_cover S.hv d d0 dq]
  constructor
  · rintro ⟨x,y,h,l,e⟩
    rcases h with h|h|h
    · exact Or.inl ⟨y,x,l,h,e⟩
    · exact Or.inr (Or.inl ⟨y,x,l,h,e⟩)
    · exact Or.inr (Or.inr ⟨y,l,by simpa [h,InjectThetaSpec.Q] using e⟩)
  · rintro (⟨y,x,l,h,e⟩|⟨y,x,l,h,e⟩|⟨y,l,e⟩)
    · exact ⟨x,y,Or.inl h,l,e⟩
    · exact ⟨x,y,Or.inr (Or.inl h),l,e⟩
    · exact ⟨S.Q-S.a+1,y,Or.inr (Or.inr rfl),l,e⟩

/-- Exact endpoint existence on an actual selector graph and actual theta
connected by a single physical blue edge. The only premise about the
selector is that its *true path spectrum* covers the gaps and all real phases are safe. Extra safe private phases are allowed.
The proof does not treat arbitrary modular labels as real walks. Every
path is factored along its actual bridge and all residual costs are paid. -/
theorem paid_selector_full_gap_target (S : InjectThetaSpec) (G : Graph n)
    (root port : Fin n) (entry : Fin S.N) (X Y R B : Nat)
    (covers : ∀ x,actualGapAllowed S x → ∃ l,Trace G root l port ∧ paidPhase S entry X Y l=x)
    (safe : ∀ l,Trace G root l port → ¬NewLabel S.a S.b S.r (paidPhase S entry X Y l))
    (late : ∀ l,Trace G root l port →
      redCount l+8*S.H≤X+R ∧ blueCount l+1+8*S.H≤Y+B ∧
      X+R-redCount l≤2*(Y+B-(blueCount l+1)) ∧
      2*(Y+B-(blueCount l+1))≤3*(X+R-redCount l)) :
    (∃ (v : Fin S.N) (p : List (Step (n+S.N))),
      Trace (oneBridgeGraph G S.graph port entry false) (root.castAdd S.N) p (v.natAdd n) ∧
      redCount p=X+R ∧ blueCount p=Y+B) ↔ ((S.a:Int)*B-R)%S.Q≠0 := by
  let D : Int := (S.a:Int)*B-R
  let d := D%S.Q
  have qpos : 0<S.Q := modulus_pos (theta_shape (hv_two_gap S.hv))
  have d0 : 0≤d := Int.emod_nonneg _ qpos.ne'
  have dq : d<S.Q := Int.emod_lt_of_pos _ qpos
  have qa : S.Q=thetaMod (S.a:Int) (S.b:Int) (S.r:Int) := rfl
  have aPos : 0<(S.a:Int) := by have h:=S.smallRA;have h2:=S.bigR;omega
  constructor
  · rintro ⟨v,p,t,rp,bp⟩ zero
    obtain ⟨l,q,tl,tq,hp,hb⟩ := bridge_trace_counts t
    have yL := sigma_in_label S v
    have lab := new_label_bounds S.hv yL
    have y0 : 0≤S.sigma v := lab.1
    have yq : S.sigma v<S.Q := by omega
    let F : Int := S.sigma entry+(S.a:Int)*((Y:Int)-blueCount l-1)-((X:Int)-redCount l)
    have rsum : (redCount q:Int)=(X:Int)+R-redCount l := by simp at hp; omega
    have bsum : (blueCount q:Int)=(Y:Int)+B-blueCount l-1 := by simp at hb; omega
    have ph := inject_theta_trace_phase S tq
    have ph' : S.sigma v=(S.sigma entry+(S.a:Int)*blueCount q-redCount q)%S.Q := by
      simpa [phaseWeight,sub_eq_add_neg,add_assoc] using ph
    rw [rsum,bsum] at ph'
    have eq : S.sigma v=(F+D)%S.Q := by
      rw [ph'];congr 1;unfold F D;ring
    have hx0 : 0≤F%S.Q := Int.emod_nonneg _ qpos.ne'
    have hxq : F%S.Q<S.Q := Int.emod_lt_of_pos _ qpos
    have df := (paid_phase_difference S.Q F D _ y0 yq).1 eq
    have ze : (S.sigma v-F%S.Q)%S.Q=0 := df.trans zero
    have sy := residue_zero_exact y0 yq hx0 hxq ze
    have sf := safe l tl
    change ¬NewLabel S.a S.b S.r (F%S.Q) at sf
    apply sf
    rw [←sy]
    exact yL
  · intro nz
    obtain ⟨x,y,pa,lab,diff⟩ := (allowed_gap_labels S d d0 dq).2 nz
    obtain ⟨l,tl,hx⟩ := covers x pa
    obtain ⟨v,hy⟩ := (sigma_image_exact S y).2 lab
    let r' := X+R-redCount l
    let b' := Y+B-(blueCount l+1)
    have L := late l tl
    have hr : 8*S.H≤r' := by dsimp [r'];omega
    have hb : 8*S.H≤b' := by dsimp [b'];omega
    have yb := new_label_bounds S.hv lab
    have yq : y<S.Q := by omega
    let F : Int := S.sigma entry+(S.a:Int)*((Y:Int)-blueCount l-1)-((X:Int)-redCount l)
    have hx' : F%S.Q=x := hx
    have rsum : (r':Int)=(X:Int)+R-redCount l := by
      unfold r';rw [Int.ofNat_sub (by omega)];push_cast;ring
    have bsum : (b':Int)=(Y:Int)+B-blueCount l-1 := by
      unfold b';rw [Int.ofNat_sub (by omega)];push_cast;ring
    have eq : y=(F+D)%S.Q := (paid_phase_difference S.Q F D y yb.1 yq).2 (by rw [hx'];exact diff)
    have phase : S.sigma v=(S.sigma entry+(S.a:Int)*b'-r')%S.Q := by
      rw [hy,eq,rsum,bsum];congr 1;unfold F D;ring
    obtain ⟨q,tq,qr,qb⟩ := inject_theta_late_saturation S entry v r' b' hr hb L.2.2.1 L.2.2.2 phase
    let p:=l.map (liftL S.N)++[(false,entry.natAdd n)]++q.map (liftR n)
    refine ⟨v,p,bridge_trace_assemble tl tq,?_⟩
    simp [p,redCount,blueCount,qr,qb]
    unfold r' b'
    omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.paid_phase_difference
#print axioms ILR.G2Jan01.Strict.allowed_gap_labels
#print axioms ILR.G2Jan01.Strict.paid_selector_full_gap_target
