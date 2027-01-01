
import G2Jan01K2GuardedCompetition
import Mathlib.Tactic.Tauto

namespace ILR.G2Jan01.K2Skeleton

structure Circle (G : Graph n) where
  root : Fin n
  trace : List (Step n)
  simple : SimpleCycle G root trace

variable {n : Nat} {G : Graph n}

def rSum (cs : List (Circle G)) : Nat := (cs.map (fun C => redCount C.trace)).sum
def bSum (cs : List (Circle G)) : Nat := (cs.map (fun C => blueCount C.trace)).sum

theorem rSum_append (l r : List (Circle G)) : rSum (l++r)=rSum l+rSum r := by
  induction l with
  | nil => simp [rSum]
  | cons c l ih =>
    simp [rSum,List.sum_cons] at ih ⊢
    omega
theorem bSum_append (l r : List (Circle G)) : bSum (l++r)=bSum l+bSum r := by
  induction l with
  | nil => simp [bSum]
  | cons c l ih =>
    simp [bSum,List.sum_cons] at ih ⊢
    omega

def Seen (u : Fin n) (p : List (Step n)) (cs : List (Circle G)) (v : Fin n) : Prop :=
  v∈u::vertices p ∨ ∃ C∈cs, v∈vertices C.trace

def RootMeets (u : Fin n) (p : List (Step n)) (C : Circle G) : Prop :=
  ∃ v, v∈u::vertices p ∧ v∈vertices C.trace

def Adj (C D : Circle G) : Prop := CirclesMeet C.trace D.trace

theorem adjComm {C D : Circle G} : Adj C D ↔ Adj D C :=
  ⟨fun ⟨v,hc,hd⟩ => ⟨v,hd,hc⟩,fun ⟨v,hc,hd⟩ => ⟨v,hd,hc⟩⟩
theorem adjSelf (C : Circle G) : Adj C C := by
  cases h : C.trace with
  | nil => have := C.simple.1; rw [h] at this; contradiction
  | cons a l =>
    refine ⟨a.2,?_,?_⟩ <;> simp [h,vertices]

def Connected (u : Fin n) (p : List (Step n)) (cs : List (Circle G)) : Prop :=
  ∀ T : Circle G → Prop,
    (∀ C∈cs, RootMeets u p C → T C) →
    (∀ C∈cs, ∀ D∈cs, Adj C D → T C → T D) →
    ∀ C∈cs,T C

/-- True directed-edge list including both source and target. -/
def edges (u : Fin n) : List (Step n) → List (Fin n × Bool × Fin n)
  | [] => []
  | (b,v)::p => (u,b,v)::edges v p

theorem Trace.edges_append {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (h : Trace G u p v) (q : List (Step n)) :
    edges u (p++q)=edges u p++edges v q := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [edges,ih]

def edgeFamily (cs : List (Circle G)) : List (Fin n × Bool × Fin n) :=
  cs.flatMap (fun C => edges C.root C.trace)

theorem Trace.endpoint_in_seen {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (h : Trace G u p v) : v∈u::vertices p := by
  induction h with
  | nil => simp
  | cons _ _ ih => simpa [vertices] using List.mem_cons_of_mem _ ih

theorem Trace.end_in_dest {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (h : Trace G u p v) (hn : 0<p.length) : v∈vertices p := by
  cases h with
  | nil => simp at hn
  | cons _ tail => exact Trace.endpoint_in_seen tail

structure Decomposition (G : Graph n) (u w : Fin n) (original : List (Step n)) where
  base : List (Step n)
  circles : List (Circle G)
  baseTrace : Trace G u base w
  baseNodup : (u::vertices base).Nodup
  exactRed : redCount original=redCount base+rSum circles
  exactBlue : blueCount original=blueCount base+bSum circles
  edgeFlow : (edges u original).Perm (edges u base++edgeFamily circles)
  support : ∀ v, v∈u::vertices original ↔ Seen u base circles v
  linked : Connected u base circles

/-- Extract actual original circle instances. Exact edge-flow, support and
rooted intersection connectivity are carried together; no abstract
period vectors are introduced. -/
theorem decompose {G : Graph n} {u w : Fin n} {p : List (Step n)}
    (hp : Trace G u p w) : Nonempty (Decomposition G u w p) := by
  have all : ∀ k, ∀ p : List (Step n), p.length=k → Trace G u p w →
      Nonempty (Decomposition G u w p) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro q hlen htrace
      by_cases nd : (u::vertices q).Nodup
      · refine ⟨⟨q,[],htrace,nd,by simp [rSum],by simp [bSum],?_,?_,?_⟩⟩
        · simp [edgeFamily]
        · intro v; simp [Seen]
        · intro T h1 h2 C hm; simp at hm
      · obtain ⟨a,c,b,o,eq,pre,hc,suf⟩ := htrace.extract_simple_cycle nd
        let rem := a++b
        have hr : Trace G u rem w := pre.append suf
        have small : rem.length<k := by
          simp [rem]
          have hpos := hc.1
          rw [eq,List.length_append,List.length_append] at hlen
          omega
        obtain ⟨D⟩ := ih rem.length small rem rfl hr
        let C : Circle G := ⟨o,c,hc⟩
        have hos : o∈u::vertices rem := by
          have hm := Trace.endpoint_in_seen pre
          rcases List.mem_cons.mp hm with h | hm'
          · exact List.mem_cons.mpr (Or.inl h)
          · apply List.mem_cons_of_mem
            unfold rem
            rw [vertices_append]
            exact List.mem_append.mpr (Or.inl hm')
        have circRoot : o∈vertices c := Trace.end_in_dest hc.2.1 hc.1
        have qSeen (z : Fin n) : z∈u::vertices q ↔ z∈u::vertices rem ∨ z∈vertices c := by
          rw [eq]
          simp [rem,vertices_append,List.mem_append,List.mem_cons]
          tauto
        refine ⟨⟨D.base,D.circles++[C],D.baseTrace,D.baseNodup,?_,?_,?_,?_,?_⟩⟩
        · have hcounts := D.exactRed
          rw [rSum_append]
          simp only [rSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,eq,redCount_append,C,rem] at hcounts ⊢
          omega
        · have hcounts := D.exactBlue
          rw [bSum_append]
          simp only [bSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,eq,blueCount_append,C,rem] at hcounts ⊢
          omega
        · have hflow := D.edgeFlow
          have h0 : edges u q = edges u a++edges o c++edges o b := by
            rw [eq]
            rw [List.append_assoc a c b,Trace.edges_append pre (c++b),Trace.edges_append hc.2.1 b]
            simp [List.append_assoc]
          have hrem := Trace.edges_append pre b
          change (edges u (a++b)).Perm _ at hflow
          rw [hrem] at hflow
          rw [h0]
          unfold edgeFamily
          simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,C]
          have flow : (edges u a++edges o c++edges o b).Perm
              ((edges u a++edges o b)++edges o c) := by
            simpa only [List.append_assoc] using
              (List.Perm.append_left (edges u a) (List.perm_append_comm : (edges o c++edges o b).Perm _))
          exact flow.trans (by simpa only [List.append_assoc] using hflow.append_right (edges o c))
        · intro z
          rw [qSeen,D.support]
          constructor
          · rintro ((hb | ⟨Z,hZ,hv⟩) | hc')
            · exact Or.inl hb
            · exact Or.inr ⟨Z,List.mem_append_left _ hZ,hv⟩
            · exact Or.inr ⟨C,by simp,hc'⟩
          · rintro (hb | ⟨Z,hZ,hv⟩)
            · exact Or.inl (Or.inl hb)
            · rcases List.mem_append.mp hZ with hZ' | he'
              · exact Or.inl (Or.inr ⟨Z,hZ',hv⟩)
              · have eZ : Z=C := by simpa using he'
                subst Z
                exact Or.inr hv
        · intro T rootStep circleStep X hX
          have old : ∀ Z∈D.circles,T Z := D.linked T
            (fun Z hz ht => rootStep Z (List.mem_append_left _ hz) ht)
            (fun Y hy Z hz ht hh => circleStep Y (List.mem_append_left _ hy) Z
              (List.mem_append_left _ hz) ht hh)
          rcases List.mem_append.mp hX with ho | hn
          · exact old X ho
          · have ex : X=C := by simpa using hn
            subst X
            have hSeen := (D.support o).1 hos
            rcases hSeen with hb | ⟨Z,hZ,hv⟩
            · exact rootStep C (by simp) ⟨o,hb,circRoot⟩
            · exact circleStep Z (List.mem_append_left _ hZ) C (by simp) ⟨o,hv,circRoot⟩ (old Z hZ)
  exact all p.length p rfl hp

theorem base_budget {G : Graph n} {u w : Fin n} {p : List (Step n)} (D : Decomposition G u w p) :
    D.base.length+1≤n := by
  have h := nodup_length_le_fin D.baseNodup
  simpa [vertices] using h

theorem three_circles_meet {G : Graph n} (pack : PackingAtMostTwo G) (A B C : Circle G) :
    Adj A B ∨ Adj A C ∨ Adj B C :=
  pack A.root B.root C.root A.trace B.trace C.trace A.simple B.simple C.simple

end ILR.G2Jan01.K2Skeleton

#print axioms ILR.G2Jan01.K2Skeleton.decompose
#print axioms ILR.G2Jan01.K2Skeleton.base_budget

