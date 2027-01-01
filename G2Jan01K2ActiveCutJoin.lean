import G2Jan01K2OneActiveDecomposition
import G2Jan01K2TwoBlockReference

namespace ILR.G2Jan01

open Fiber
open K2Skeleton

def componentGroup (G : Graph n) (a : Fin n) : CircleGroup G :=
  fun _ c=> ∀ z∈vertices c, z∈component G a

theorem component_group_meets (G : Graph n) (a : Fin n)
    (pack : RegionPackingOne (G:=G) (component G a)) : GroupIntersects G (componentGroup G a) := by
  intro v p w q hp hq pR qR
  exact pack ⟨v,p,hp⟩ ⟨w,q,hq⟩ pR qR

theorem component_group_complement_meets (G : Graph n) (pack : PackingAtMostTwo G)
    (A : Circle G) : GroupIntersects G (fun v p=>¬componentGroup G A.root v p) := by
  intro v p w q hp hq pOut qOut
  have Areg : CircleRegion (component G A.root) A := by
    intro z hz
    exact (component_mem _ _).2 (circle_state_same A z hz)
  have dis : ∀ (C : Circle G), ¬CircleRegion (component G A.root) C→CircleDisjoint C.trace A.trace := by
    intro C notIn z hz hA
    have zsame := (component_mem _ _).1 (Areg z hA)
    have csame := circle_state_same C z hz
    have sameRoot := same_trans zsame (same_symm csame)
    apply notIn
    intro v hv
    exact (component_mem _ _).2 (same_trans sameRoot (circle_state_same C v hv))
  exact complement_cycles_meet pack A.simple hp hq (dis ⟨v,p,hp⟩ pOut) (dis ⟨w,q,hq⟩ qOut)

/-- One active SCC block with fixed actual exterior. The original block,
rather than an extracted target-only subgraph, determines the genuine
anchor and entire remaining true circle list. -/
theorem cubic_one_active_cut (G : Graph n) (U : InputSupport n)
    (pack : PackingAtMostTwo G) (A : Circle G)
    (pA : RegionPackingOne (G:=G) (component G A.root))
    {u x y w : Fin n} {pre block suf : List (Step n)} (color : Bool)
    (hit : entry U color u=true)
    (hpre : Trace G u pre x) (hblock : Trace G x block y) (hsuf : Trace G y suf w)
    (region : InRegion (component G A.root) x block)
    (budget : pre.length+suf.length+(component G A.root).card≤n)
    (iso : IsPoint (inputSet G U (totalRed color (pre++block++suf)) (totalBlue color (pre++block++suf))) w) :
    ∃ i j : Nat, i+j≤cubicCap n ∧ IsPoint (inputSet G U i j) w := by
  let p := pre++block++suf
  have np : 0<n := by have q := u.isLt; omega
  have nn : n≤n*n := by have q := Nat.mul_le_mul_left n np; simpa using q
  have ns : n*n≤n*n*n := by have q := Nat.mul_le_mul_left (n*n) np; simpa using q
  by_cases nd : (x::vertices block).Nodup
  · have q := noDup_card_region nd region
    simp only [List.length_cons,vertices_length] at q
    have cnt := total_counts_length color p
    simp only [p,List.length_append] at cnt
    refine ⟨totalRed color p,totalBlue color p,?_,iso⟩
    simp only [cubicCap,p]
    omega
  · obtain ⟨L⟩ := compress_local hblock (component G A.root) region nd
    let ref := pre++L.base++suf
    let P := componentGroup G A.root
    have refTr : Trace G u ref w := (hpre.append L.actual).append hsuf
    have refLen : ref.length+1≤6*n := by
      have q := L.small
      simp only [ref,List.length_append]
      omega
    have anchored : ∀ v c, SimpleCycle G v c→P v c→∃ z,z∈vertices c ∧ z∈u::vertices ref := by
      intro v c cy hP
      obtain ⟨z,zc,zl⟩ := local_all_circles_meet L pA ⟨v,c,cy⟩ hP
      refine ⟨z,zc,?_⟩
      simp only [ref,vertices_append,List.mem_cons,List.mem_append] at zl ⊢
      rcases zl with h|h
      · subst z
        have h := Trace.endpoint_in_seen hpre
        simp only [List.mem_cons] at h
        rcases h with g|g
        · exact Or.inl g
        · exact Or.inr (Or.inl (Or.inl g))
      · exact Or.inr (Or.inl (Or.inr h))
    let xs := L.rest.map (fun C=>circleVector C.trace)
    have mem : ∀ v∈xs, v∈selectedVectors G P := by
      intro v h
      obtain ⟨C,hC,eq⟩ := List.mem_map.mp h
      exact (selectedVectors_iff G _ _).mpr ⟨C.root,C.trace,C.simple,L.restRegion C hC,eq.symm⟩
    have rel : inc (totalRed color p,totalBlue color p)=plus (inc (totalRed color ref,totalBlue color ref)) (mass xs) := by
      rw [show mass xs=inc (rSum L.rest,bSum L.rest) from circleInstance_mass L.rest]
      apply Prod.ext
      · have q := L.redExact
        simp only [p,ref,inc,plus,totalRed,redCount_append,Int.ofNat_add]
        omega
      · have q := L.blueExact
        simp only [p,ref,inc,plus,totalBlue,blueCount_append,Int.ofNat_add]
        omega
    exact cubic_one_active_reference G U P (component_group_meets G A.root pA)
      (component_group_complement_meets G pack A) u w ref color hit refTr refLen anchored
      (totalRed color p,totalBlue color p) iso xs mem rel

end ILR.G2Jan01
#print axioms ILR.G2Jan01.component_group_complement_meets
#print axioms ILR.G2Jan01.cubic_one_active_cut
