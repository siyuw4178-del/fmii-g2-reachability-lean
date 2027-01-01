
import G2Jan01K2SkeletonDecompose
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

namespace ILR.G2Jan01.K2Skeleton
variable {n : Nat} {G : Graph n} {u : Fin n} {p : List (Step n)}

inductive Buildable (u : Fin n) (p : List (Step n)) : List (Circle G) → Prop where
  | nil : Buildable u p []
  | snoc {L : List (Circle G)} {C : Circle G} :
      Buildable u p L → (RootMeets u p C ∨ ∃ D∈L, Adj D C) → Buildable u p (L++[C])

theorem add_root {L : List (Circle G)} {C : Circle G} (h : Buildable u p L)
    (hr : RootMeets u p C) : Buildable u p (L++[C]) := h.snoc (Or.inl hr)
theorem add_adj {L : List (Circle G)} {C D : Circle G} (h : Buildable u p L)
    (hm : D∈L) (ha : Adj D C) : Buildable u p (L++[C]) := h.snoc (Or.inr ⟨D,hm,ha⟩)

theorem root_neighbor {cs : List (Circle G)} (h : Connected u p cs) (A : Circle G) (ha : A∈cs) :
    ∃ C∈cs, RootMeets u p C := by
  classical
  by_contra! none
  exact h (fun _ => False) (fun C hm hn => none C hm hn)
    (fun _ _ _ _ _ hf => hf) A ha

/-- At most five original circle instances suffice to connect two disjoint
dominating anchors to the actual root path; repeated values are harmless
at this stage and removed before physical insertion. -/
theorem two_anchor_short {cs : List (Circle G)} (hc : Connected u p cs)
    (A B X : Circle G) (ha : A∈cs) (hb : B∈cs) (hx : X∈cs)
    (hroot : RootMeets u p X) (hxa : Adj X A) (disj : ¬Adj A B)
    (dom : ∀ C∈cs, Adj A C ∨ Adj B C) :
    ∃ L : List (Circle G), L.length≤5 ∧ L⊆cs ∧ Buildable u p L ∧ A∈L ∧ B∈L := by
  classical
  have br : Buildable u p [X,A] := by
    have h0 : Buildable u p [X] := add_root Buildable.nil hroot
    exact add_adj h0 (by simp) hxa
  by_cases has : ∃ Y∈cs, RootMeets u p Y ∧ Adj Y B
  · obtain ⟨Y,hy,hr,hYB⟩ := has
    have br' : Buildable u p [X,A,Y] := add_root br hr
    have br'' : Buildable u p [X,A,Y,B] := add_adj br' (by simp) hYB
    exact ⟨[X,A,Y,B],by simp,by intro Z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> assumption,
      br'',by simp,by simp⟩
  · have cross : ∃ Y∈cs, ∃ Z∈cs, Adj A Y ∧ Adj Y Z ∧ Adj Z B := by
      by_contra! cut
      apply disj
      exact hc (fun D => Adj A D)
        (fun D hd hr => (dom D hd).resolve_right (fun hBD => has ⟨D,hd,hr,adjComm.mp hBD⟩))
        (fun Y hy Z hz hYZ hAY => (dom Z hz).resolve_right
          (fun hBZ => cut Y hy Z hz hAY hYZ (adjComm.mp hBZ)))
        B hb
    obtain ⟨Y,hy,Z,hz,hAY,hYZ,hZB⟩ := cross
    have br₁ : Buildable u p [X,A,Y] := add_adj br (by simp) hAY
    have br₂ : Buildable u p [X,A,Y,Z] := add_adj br₁ (by simp) hYZ
    have br₃ : Buildable u p [X,A,Y,Z,B] := add_adj br₂ (by simp) hZB
    exact ⟨[X,A,Y,Z,B],by simp,by intro W hm; simp at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> assumption,
      br₃,by simp,by simp⟩

structure Pick (u : Fin n) (p : List (Step n)) (cs : List (Circle G)) (anchor : Circle G) where
  nodes : List (Circle G)
  few : nodes.length≤5
  subset : nodes⊆cs
  connected : Buildable u p nodes
  hasAnchor : anchor∈nodes
  dominates : ∀ C∈cs, ∃ A∈nodes, Adj A C

theorem short_pick {cs : List (Circle G)} (hc : Connected u p cs)
    (pack : PackingAtMostTwo G) (A : Circle G) (ha : A∈cs) :
    Nonempty (Pick u p cs A) := by
  classical
  obtain ⟨X,hX,hroot⟩ := root_neighbor hc A ha
  by_cases touch : ∀ C∈cs, Adj A C
  · have b1 : Buildable u p [X] := add_root Buildable.nil hroot
    have b2 : Buildable u p [X,A] := add_adj b1 (by simp) (adjComm.mp (touch X hX))
    refine ⟨⟨[X,A],by simp,?_,b2,by simp,?_⟩⟩
    · intro Z hz
      simp at hz
      rcases hz with rfl|rfl <;> assumption
    · intro C hC
      exact ⟨A,by simp,touch C hC⟩
  · push_neg at touch
    obtain ⟨B,hB,disj⟩ := touch
    have dom C (hC : C∈cs) : Adj A C ∨ Adj B C :=
      (three_circles_meet pack A B C).resolve_left disj
    have ex : ∃ L : List (Circle G), L.length≤5 ∧ L⊆cs ∧ Buildable u p L ∧ A∈L ∧ B∈L := by
      rcases dom X hX with h | h
      · exact two_anchor_short hc A B X ha hB hX hroot (adjComm.mp h) disj dom
      · obtain ⟨L,hLen,sub,conn,h1,h2⟩ := two_anchor_short hc B A X hB ha hX hroot
          (adjComm.mp h) (fun hb => disj (adjComm.mp hb)) (fun C hC => (dom C hC).symm)
        exact ⟨L,hLen,sub,conn,h2,h1⟩
    obtain ⟨L,hl,hs,hc,hA,hB'⟩ := ex
    refine ⟨⟨L,hl,hs,hc,hA,?_⟩⟩
    intro C hC
    rcases dom C hC with h | h
    · exact ⟨A,hA,h⟩
    · exact ⟨B,hB',h⟩

/-- Remove repeated selections before paying true circle edge-flow. -/
theorem dedup_buildable {L : List (Circle G)} (h : Buildable u p L) :
    ∃ D : List (Circle G), D.Nodup ∧ D.length≤L.length ∧
      (∀ C, C∈D ↔ C∈L) ∧ Buildable u p D := by
  classical
  induction h with
  | nil => exact ⟨[],by simp,Nat.le_refl _,fun _ => Iff.rfl,.nil⟩
  | @snoc L C old hjoin ih =>
    obtain ⟨D,nd,len,mem,build⟩ := ih
    by_cases seen : C∈D
    · refine ⟨D,nd,by simp; omega,?_,build⟩
      intro Q
      rw [List.mem_append,List.mem_singleton]
      constructor
      · exact fun h => Or.inl ((mem Q).1 h)
      · rintro (h | rfl)
        · exact (mem Q).2 h
        · exact seen
    · have b : Buildable u p (D++[C]) := build.snoc (by
        rcases hjoin with r | ⟨A,hA,ha⟩
        · exact Or.inl r
        · exact Or.inr ⟨A,(mem A).2 hA,ha⟩)
      refine ⟨D++[C],?_,by simp; omega,?_,b⟩
      · exact List.nodup_append.mpr ⟨nd,by simp,by intro a ha hb; simp at hb; subst a; contradiction⟩
      · intro Q
        simp only [List.mem_append,List.mem_singleton,mem]

theorem short_pick_distinct {cs : List (Circle G)} (hc : Connected u p cs)
    (pack : PackingAtMostTwo G) (A : Circle G) (ha : A∈cs) :
    ∃ P : Pick u p cs A, P.nodes.Nodup := by
  obtain ⟨P⟩ := short_pick hc pack A ha
  obtain ⟨D,nd,hl,hm,hb⟩ := dedup_buildable P.connected
  refine ⟨⟨D,Nat.le_trans hl P.few,(fun C hC => P.subset ((hm C).1 hC)),hb,
    (hm A).2 P.hasAnchor,?_⟩,nd⟩
  intro C hc'
  obtain ⟨X,hX,h⟩ := P.dominates C hc'
  exact ⟨X,(hm X).2 hX,h⟩

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.two_anchor_short
#print axioms ILR.G2Jan01.K2Skeleton.short_pick_distinct

