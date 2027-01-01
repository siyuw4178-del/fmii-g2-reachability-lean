import G2Jan01StrictCore

namespace ILR.G2Jan01.Strict
open Sparse K2Skeleton
variable {n : Nat} {G : Graph n}

theorem trace_weak (t : Trace G u p v) : WeakReach G u v := by
  induction t with
  | nil => exact .refl _
  | @cons u z v col p edge tail ih =>
    have e : UndirEdge G u z := by
      cases col
      · exact Or.inr (Or.inl edge)
      · exact Or.inl edge
    exact .trans (.edge e) ih

theorem trace_incoming {u v : Fin n} {p : List (Step n)} (t : Trace G u p v)
    (uv : u≠v) : ∃ z,G.red z v=true ∨ G.blue z v=true := by
  induction t with
  | nil => exact False.elim (uv rfl)
  | @cons u z v col p edge tail ih =>
    by_cases e : z=v
    · subst z
      cases col
      · exact ⟨u,Or.inr edge⟩
      · exact ⟨u,Or.inl edge⟩
    · exact ih e

/-- Actual rooted directed reachability from the literal sole input:
all-state local reachability itself forces this fact, so weak connection
in this strict class is not an independent extra burden. -/
theorem sole_input_reaches_all (S : FMII.System n 1) (Sred : SingleRedFirst S)
    (lr : S.LocallyReachable) (np : 0<n) (v : Fin n) :
    ∃ p : List (Step n),Trace S.graph ⟨0,np⟩ p v := by
  obtain ⟨N,hN,hcone⟩ := lr
  have reach := (S.cone_iff N hN).1 hcone
  obtain ⟨ch,i,j,_,_,iso⟩ := reach.2 v
  have hit : inputSet S.graph (S.inputs ch) i.val j.val v=true := iso.hit
  rw [single_red_first_support S Sred np] at hit
  obtain ⟨col,x,p,ent,t,_,_⟩ := (inputSet_iff_physical_trace S.graph _ _ _ _).1 hit
  cases col
  · simp [entry,empty] at ent
  · have e : x=(⟨0,np⟩ : Fin n) := by simpa [entry,single] using ent
    subst x
    exact ⟨p,t⟩

theorem sole_input_weak_connection (S : FMII.System n 1) (Sred : SingleRedFirst S)
    (lr : S.LocallyReachable) (np : 0<n) : WeaklyConnected S.graph := by
  intro u v
  obtain ⟨p,hp⟩ := sole_input_reaches_all S Sred lr np u
  obtain ⟨q,hq⟩ := sole_input_reaches_all S Sred lr np v
  exact .trans (weak_symm (trace_weak hp)) (trace_weak hq)

theorem nonroot_has_incoming (S : FMII.System n 1) (Sred : SingleRedFirst S)
    (lr : S.LocallyReachable) (np : 0<n) (v : Fin n)
    (v0 : v≠(⟨0,np⟩ : Fin n)) :
    ∃ z,S.graph.red z v=true ∨ S.graph.blue z v=true := by
  obtain ⟨p,t⟩ := sole_input_reaches_all S Sred lr np v
  exact trace_incoming t (Ne.symm v0)

theorem no_more_than_two_outgoing_nonroot (S : FMII.System n 1) (Sred : SingleRedFirst S)
    (lr : S.LocallyReachable) (np : 0<n) (deg : DegreeThree S.graph)
    (v : Fin n) (v0 : v≠(⟨0,np⟩ : Fin n)) :
    outCount S.graph.red v+outCount S.graph.blue v≤2 := by
  obtain ⟨z,h⟩ := nonroot_has_incoming S Sred lr np v v0
  have cap := deg v
  unfold physicalDegree at cap
  rcases h with h|h
  · have r := (inCount_positive_iff S.graph.red v).2 ⟨z,h⟩
    omega
  · have b := (inCount_positive_iff S.graph.blue v).2 ⟨z,h⟩
    omega

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.sole_input_reaches_all
#print axioms ILR.G2Jan01.Strict.sole_input_weak_connection
#print axioms ILR.G2Jan01.Strict.nonroot_has_incoming
#print axioms ILR.G2Jan01.Strict.no_more_than_two_outgoing_nonroot

