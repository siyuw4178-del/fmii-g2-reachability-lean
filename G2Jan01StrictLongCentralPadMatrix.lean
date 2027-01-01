import G2Jan01StrictLongCentralPadClass

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m k : Nat} {G : Graph (cost d X+m)}

noncomputable def padMatrix (G : Graph (cost d X+m)) (pos : 0<k) :
    FMII.System (cost d X+m+k) 1 where
  A₁ v u := if (padded G pos).red u v then 1 else 0
  A₂ v u := if (padded G pos).blue u v then 1 else 0
  B₁ v _ := if v.val=0 then 1 else 0
  B₂ _ _ := 0
  A₁_nonneg _ _ := by split <;> norm_num
  A₂_nonneg _ _ := by split <;> norm_num
  B₁_nonneg _ _ := by split <;> norm_num
  B₂_nonneg _ _ := by norm_num

theorem pad_matrix_graph (pos : 0<k) : (padMatrix G pos).graph=padded G pos := by
  have r : (padMatrix G pos).graph.red=(padded G pos).red := by
    funext u v
    cases h : (padded G pos).red u v <;> simp [FMII.System.graph,padMatrix,h]
  have b : (padMatrix G pos).graph.blue=(padded G pos).blue := by
    funext u v
    cases h : (padded G pos).blue u v <;> simp [FMII.System.graph,padMatrix,h]
  cases eq : (padMatrix G pos).graph
  generalize e : padded G pos=J at *
  cases J
  rw [eq] at r b
  simp at r b
  subst_vars
  rfl

theorem pad_matrix_pinned (pos : 0<k) : SingleRedFirst (padMatrix G pos) :=
  ⟨by intro v i;rfl,by intro v i;rfl⟩

theorem pad_matrix_inputs (pos : 0<k) :
    (padMatrix G pos).inputs=padInputs d X m k := by
  rw [single_red_first_support _ (pad_matrix_pinned pos) (by unfold cost;omega)]
  rfl

theorem padded_certified_lower (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    {P : Nat} (pp : 0<P) (res : BranchResidues G P) (right : RightAllIsolated G)
    (rank : OutsideRankTwo G) (restr : Restrained G) (poly : OuterPolygonCertified G)
    (width : WidthTwoCertified G) (pos : 0<k) :
    ∃ (S : FMII.System (cost d X+m+k) 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ 2 * (d+1+d*P)≤S.lri h := by
  let S := padMatrix G pos
  obtain ⟨N,reach⟩ := padded_lr hd fit C A pos (full_pointwise hd fit C A pp res right)
  have lr : S.LocallyReachable := by
    refine ⟨N,reach.1,?_⟩
    rw [S.cone_iff N reach.1]
    change IsReachableIn (padMatrix G pos).graph (padMatrix G pos).inputs N
    rw [pad_matrix_graph,pad_matrix_inputs]
    exact reach
  have pins : SingleRedFirst S := pad_matrix_pinned pos
  have weak := sole_input_weak_connection S pins lr (by unfold cost;omega)
  have cl := padded_classA hd C rank pos
  obtain ⟨r,p,w⟩ := padded_structure hd fit C A pos restr poly width
  have rc := (restrained_iff_numeric (padded G pos)).mp r
  refine ⟨S,lr,⟨pins,?_⟩,?_⟩
  · change StrictGraphCertified (padMatrix G pos).graph
    rw [pad_matrix_graph]
    change WeaklyConnected (padMatrix G pos).graph at weak
    rw [pad_matrix_graph] at weak
    exact ⟨⟨cl,weak,rc.1,rc.2⟩,p,w⟩
  · obtain ⟨p,co⟩ := S.lri_spec lr
    have h := (S.cone_iff _ p).mp co
    change IsReachableIn (padMatrix G pos).graph (padMatrix G pos).inputs _ at h
    rw [pad_matrix_graph,pad_matrix_inputs] at h
    exact padded_lri_lower hd fit C pp res pos _ h

/-- Exactly the requested n physical states, not a larger n+o(n) system.
The additional states form the pure-red tail, attached by one genuine
red arc; all old singleton supports survive, every new state has its
own singleton, the first target remains t=prod, and all strict graph
certificates are maintained. -/
theorem exact_n_finite_product_lower (n : Nat) (budget : cost d X+m≤n)
    (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (qs : List Nat) (pair : qs.Pairwise Nat.Coprime) (positive : ∀ q∈qs,0<q)
    (owner : Fin m→Option Nat) (slope : Nat→Nat)
    (sInv : ∀ q∈qs,q.Coprime (slope q)) (dInv : ∀ q∈qs,q.Coprime d)
    (O : OwnedPhase G qs owner slope) (right : RightAllIsolated G)
    (rank : OutsideRankTwo G) (restr : Restrained G) (poly : OuterPolygonCertified G) (width : WidthTwoCertified G) :
    ∃ (S : FMII.System n 1) (h : S.LocallyReachable),
      StrictSystemCertified S ∧ 2 * (d+1+d*qs.prod)≤S.lri h := by
  by_cases eq : cost d X+m=n
  · rw [←eq]
    exact finite_product_lower hd fit C A qs pair positive owner slope sInv dInv O right rank restr poly width
  · let k := n-(cost d X+m)
    have pos : 0<k := by dsimp [k];omega
    have size : cost d X+m+k=n := by dsimp [k];omega
    rw [←size]
    exact padded_certified_lower hd fit C A (product_pos qs positive)
      (branch_residues_from_owned qs pair owner slope sInv dInv O) right rank restr poly width pos

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.pad_matrix_graph
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_certified_lower
#print axioms ILR.G2Jan01.Strict.LongCentral.exact_n_finite_product_lower

