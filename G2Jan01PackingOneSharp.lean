import G2Jan01PackingOne

/-! A real red-only path attains horizon n with exactly one red injection,
no blue injection and no directed cycle. This closes the finite sharpness
certificate, not a statistical or asymptotic extrapolation. -/
namespace ILR.G2Jan01

def redChain (n : Nat) : Graph n :=
  ⟨(fun u v => decide (u.val+1=v.val)), fun _ _ => false⟩

def redChainInput (n : Nat) : InputSupport n :=
  ⟨(fun v => decide (v.val=0)), fun _ => false⟩

def redChainInputs (n : Nat) : Inputs n 1 :=
  fun _ => redChainInput n

theorem red_chain_walk_of_val {n : Nat} (v : Fin n) :
    Walk (redChain n) (redChainInput n).red v.val 0 v := by
  have any : ∀ k : Nat, ∀ v : Fin n, v.val=k →
      Walk (redChain n) (redChainInput n).red k 0 v := by
    intro k
    induction k with
    | zero =>
      intro v hv
      exact Walk.start (by simp [redChainInput,hv])
    | succ k ih =>
      intro v hv
      let u : Fin n := ⟨k,by have := v.isLt; omega⟩
      exact Walk.red (ih u rfl) (by simp [redChain,u,hv,Nat.succ_eq_add_one])
  exact any v.val v rfl

theorem red_chain_trace {n : Nat} {u v : Fin n} {p : List (Step n)}
    (t : Trace (redChain n) u p v) :
    v.val = u.val+p.length ∧ blueCount p = 0 := by
  induction t with
  | nil u => simp [blueCount]
  | @cons u v w c p he tl ih =>
    cases c
    · simp [edge,redChain] at he
    · have hs : u.val+1=v.val := by simpa [edge,redChain] using he
      constructor
      · simp only [List.length_cons]
        omega
      · simpa [blueCount] using ih.2

theorem red_chain_packing (n : Nat) : PackingAtMostOne (redChain n) := by
  intro u v p q h _
  have e := (red_chain_trace h.2.1).1
  have hpos : 0 < p.length := h.1
  exact False.elim (by omega)

theorem red_chain_support (n i j : Nat) (v : Fin n) :
    inputSet (redChain n) (redChainInput n) i j v = true ↔ i=v.val+1 ∧ j=0 := by
  constructor
  · intro hh
    obtain ⟨c,u,p,hu,hw,hr,hb⟩ :=
      (inputSet_iff_physical_trace (redChain n) (redChainInput n) i j v).mp hh
    have hwalk := red_chain_trace hw
    cases c
    · simp [entry,redChainInput] at hu
    · have zero : u.val=0 := by simpa [entry,redChainInput] using hu
      have len := counts_length p
      simp only [totalRed,totalBlue,if_true, Nat.add_zero] at hr hb
      omega
  · rintro ⟨ri,bj⟩
    subst i
    subst j
    exact (inputSet_iff_walk _ _ _ _ _).mpr (InputWalk.red (red_chain_walk_of_val v))

theorem red_chain_reachable_iff {n N : Nat} (npos : 0<n) :
    IsReachableIn (redChain n) (redChainInputs n) N ↔ n≤N := by
  constructor
  · intro h
    let last : Fin n := ⟨n-1,by omega⟩
    obtain ⟨k,i,j,_,ij,w⟩ := h.2 last
    have hit : inputSet (redChain n) (redChainInput n) i.val j.val last = true := w.hit
    obtain ⟨a,b⟩ := (red_chain_support n i.val j.val last).mp hit
    have e : last.val=n-1 := rfl
    omega
  · intro enough
    refine ⟨by omega,?_⟩
    intro s
    have hspos : s.val<n := s.isLt
    refine ⟨⟨0,by decide⟩,⟨s.val+1,by omega⟩,⟨0,by omega⟩,by simp,by simp; omega,?_⟩
    intro v
    change inputSet (redChain n) (redChainInput n) (s.val+1) 0 v = single s v
    by_cases e : v=s
    · subst v
      have h := (red_chain_support n (s.val+1) 0 s).mpr ⟨rfl,rfl⟩
      simpa [single] using h
    · cases hh : inputSet (redChain n) (redChainInput n) (s.val+1) 0 v with
      | false => simp [single,e]
      | true =>
        have same := (red_chain_support n (s.val+1) 0 v).mp hh
        exact False.elim (e (Fin.ext (by omega)))

/-- Feedback vertex set of size ≤ 1 is witnessed by one common vertex
(the acyclic case is vacuous; n≥1 lets us choose any vertex). -/
theorem packing_from_one_feedback_vertex (G : Graph n) (z : Fin n)
    (hits : ∀ u p, SimpleCycle G u p → z ∈ vertices p) :
    PackingAtMostOne G := by
  intro u v p q hp hq
  exact ⟨z,hits u p hp,hits v q hq⟩

theorem one_feedback_locally_reachable_n (G : Graph n) (U : Inputs n m) (z : Fin n)
    (hits : ∀ u p, SimpleCycle G u p → z ∈ vertices p) (h : LocallyReachable G U) :
    IsReachableIn G U n := by
  have pos : 0<n := by have := z.isLt; omega
  exact packing_one_locally_reachable_n G U pos (packing_from_one_feedback_vertex G z hits) h

end ILR.G2Jan01

#print axioms ILR.G2Jan01.red_chain_packing
#print axioms ILR.G2Jan01.red_chain_support
#print axioms ILR.G2Jan01.red_chain_reachable_iff
#print axioms ILR.G2Jan01.packing_from_one_feedback_vertex
#print axioms ILR.G2Jan01.one_feedback_locally_reachable_n
