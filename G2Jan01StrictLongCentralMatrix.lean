import G2Jan01StrictLongCentralClassA
import G2Jan01StrictLongCentralWidth

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse ILR.G2Jan01.W1
variable {d X m : Nat} {G : Graph (cost d X+m)}

/-- The actual remaining right-module/selector isolation condition, in
the same original support model, not pre-assumed for the central states. -/
def RightAllIsolated (G : Graph (cost d X+m)) : Prop :=
  ∀ v : Fin m,∃ x y,IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) (v.natAdd (cost d X))

theorem full_pointwise (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pos : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G) :
    ∀ v : Fin (cost d X+m),∃ x y,IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) v := by
  intro v
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases e : v=target
    · subst v
      exact ⟨d+d*P,d+1+d*P,(target_first hd C res pos).1⟩
    · exact central_early_survives hd fit C A v e
  · exact right v

theorem full_locally_reachable (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pos : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G) :
    LocallyReachable G (inputsFull d X m) := by
  classical
  choose x y h using full_pointwise hd fit C A pos res right
  let N := 1+Finset.univ.sup (fun v : Fin (cost d X+m)=>x v+1+y v)
  refine ⟨N,?_⟩
  refine ⟨by dsimp [N];omega,?_⟩
  intro v
  have le : x v+1+y v≤N := by
    have b : x v+1+y v≤Finset.univ.sup (fun w : Fin (cost d X+m)=>x w+1+y w) :=
      Finset.le_sup (f:=fun w=>x w+1+y w) (Finset.mem_univ v)
    dsimp [N]
    omega
  exact ⟨0,⟨x v+1,by omega⟩,⟨y v,by omega⟩,by change 0<x v+1+y v;omega,by change x v+1+y v≤N;omega,h v⟩

theorem arbitrary_full_walk_weak {u v : Fin (cost d X+m)} (p : Walk G (single u) x y v) :
    WeakReach G u v := by
  induction p with
  | @start w h=>
    have e : w=u := by simpa [single] using h
    subst w;exact .refl _
  | red _ e ih=>exact .trans ih (.edge (Or.inl e))
  | blue _ e ih=>exact .trans ih (.edge (Or.inr (Or.inl e)))

theorem full_weak_connected (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pos : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G) :
    WeaklyConnected G := by
  have h : ∀ v : Fin (cost d X+m),WeakReach G rootFull v := by
    intro v
    obtain ⟨x,y,iso⟩ := full_pointwise hd fit C A pos res right v
    exact arbitrary_full_walk_weak ((full_input x y _).mp iso.hit)
  intro u v
  exact .trans (weak_symm (h u)) (h v)

noncomputable def matrixSystem (G : Graph (cost d X+m)) : FMII.System (cost d X+m) 1 where
  A₁ v u := if G.red u v then 1 else 0
  A₂ v u := if G.blue u v then 1 else 0
  B₁ v _ := if v.val=0 then 1 else 0
  B₂ _ _ := 0
  A₁_nonneg _ _ := by split <;> norm_num
  A₂_nonneg _ _ := by split <;> norm_num
  B₁_nonneg _ _ := by split <;> norm_num
  B₂_nonneg _ _ := by norm_num

theorem matrix_graph : (matrixSystem G).graph=G := by
  have r : (matrixSystem G).graph.red=G.red := by
    funext u v
    cases h : G.red u v <;> simp [FMII.System.graph,matrixSystem,h]
  have b : (matrixSystem G).graph.blue=G.blue := by
    funext u v
    cases h : G.blue u v <;> simp [FMII.System.graph,matrixSystem,h]
  cases eq : (matrixSystem G).graph
  cases G
  rw [eq] at r b
  simp at r b
  subst_vars
  rfl

theorem matrix_pinned : SingleRedFirst (matrixSystem G) := ⟨by intro v i;rfl,by intro v i;rfl⟩

theorem matrix_inputs : (matrixSystem G).inputs=inputsFull d X m := by
  rw [single_red_first_support _ matrix_pinned (by unfold cost;omega)]
  rfl

theorem matrix_lr (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pos : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G) :
    (matrixSystem G).LocallyReachable := by
  obtain ⟨N,h⟩ := full_locally_reachable hd fit C A pos res right
  refine ⟨N,h.1,?_⟩
  rw [(matrixSystem G).cone_iff N h.1,matrix_graph,matrix_inputs]
  exact h

theorem matrix_lri_lower (hd : 3≤d) (C : CentralExtension G) {P : Nat}
    (res : BranchResidues G P) (h : (matrixSystem G).LocallyReachable) :
    2 * (d + 1 + d*P) ≤ (matrixSystem G).lri h := by
  obtain ⟨pos,cone⟩ := (matrixSystem G).lri_spec h
  have reach := ((matrixSystem G).cone_iff _ pos).mp cone
  rw [matrix_graph,matrix_inputs] at reach
  exact original_reachability_lower hd C P res _ reach

/-- Finite terminal of the sharp paper on the actual matrix semantics.
The single-red input, central clock, masking, all non-target central
witnesses, same model ClassA, weak connectivity and LRI lower are proved.
The remaining external group isolation, exact residue and full graph
degree/polygon/bag assembly interfaces are deliberately explicit. -/
theorem finite_certified_lower (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pos : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G)
    (rank : OutsideRankTwo G) (restr : Restrained G) (poly : OuterPolygonCertified G)
    (width : WidthTwoCertified G) :
    ∃ (S : FMII.System (cost d X+m) 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ 2 * (d+1+d*P)≤S.lri h := by
  let S := matrixSystem G
  have h := matrix_lr hd fit C A pos res right
  have A' := full_classA hd C rank
  have weak := full_weak_connected hd fit C A pos res right
  have rc := (restrained_iff_numeric G).mp restr
  refine ⟨S,h,?_,matrix_lri_lower hd C res h⟩
  refine ⟨matrix_pinned,?_⟩
  change StrictGraphCertified (matrixSystem G).graph
  rw [matrix_graph]
  exact ⟨⟨A',weak,rc.1,rc.2⟩,poly,width⟩

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.full_locally_reachable
#print axioms ILR.G2Jan01.Strict.LongCentral.full_weak_connected
#print axioms ILR.G2Jan01.Strict.LongCentral.matrix_graph
#print axioms ILR.G2Jan01.Strict.LongCentral.matrix_pinned
#print axioms ILR.G2Jan01.Strict.LongCentral.matrix_lri_lower
#print axioms ILR.G2Jan01.Strict.LongCentral.finite_certified_lower

