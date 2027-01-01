import G2Jan01SparseBridgePorts

namespace ILR.G2Jan01.Sparse

abbrev oldN (As : List ThetaSpec) (T : Nat) := 3+(nonclock As T 0).size
abbrev addedN (As : List ThetaSpec) (pad : Nat) := extraN (As.length+1) pad
abbrev oldChannels (As : List ThetaSpec) (T : Nat) := (nonclock As T 0).size+1

def connectedInputs (As : List ThetaSpec) (T pad : Nat) :
    Inputs (oldN As T+addedN As pad) (oldChannels As T+addedN As pad) :=
  fun k => Fin.addCases
    (fun r => joinInput (sparseInputs As T 0 r) (emptyInput (addedN As pad)))
    (fun z => pointInput (z.natAdd (oldN As T))) k

theorem input_ext_manual {U V : InputSupport n} (hr : U.red=V.red) (hb : U.blue=V.blue) : U=V := by
  cases U
  cases V
  simp_all

theorem joined_point_left (v : Fin n) (m : Nat) :
    joinInput (pointInput v) (emptyInput m) = pointInput (v.castAdd m) := by
  apply input_ext_manual <;> funext z
  · rcases fin_join_cases z with ⟨w,rfl⟩|⟨w,rfl⟩
    · change joinSupport (single v) (fun _=>false) (w.castAdd m)=single (v.castAdd m) (w.castAdd m)
      have e : w.castAdd m=v.castAdd m ↔ w=v := by
        constructor
        · intro h; apply Fin.ext; have e := congrArg (fun q : Fin (n+m) => q.val) h; simpa using e
        · intro h; rw [h]
      simp [single,e]
    · have ne : w.natAdd n≠v.castAdd m := by
        intro h
        have h' := congrArg Fin.val h
        simp at h'
        have := v.isLt
        omega
      change joinSupport (single v) (fun _=>false) (w.natAdd n)=single (v.castAdd m) (w.natAdd n)
      simp [single,ne]
  · rcases fin_join_cases z with ⟨w,rfl⟩|⟨w,rfl⟩ <;> simp [sparseInputs,pointInput,joinInput,emptyInput]

theorem old_private_point (As : List ThetaSpec) (T : Nat) (v : Fin (nonclock As T 0).size) :
    sparseInputs As T 0 v.succ = pointInput (v.natAdd 3) := by
  apply input_ext_manual <;> funext z
  · rcases fin_join_cases z with ⟨w,rfl⟩|⟨w,rfl⟩
    · have ne : w.castAdd (nonclock As T 0).size≠v.natAdd 3 := by
        intro e
        have h:=congrArg Fin.val e
        simp at h
        have := w.isLt
        omega
      change joinSupport (fun _ : Fin 3 => false) (single v) (w.castAdd _)=single (v.natAdd 3) (w.castAdd _)
      simp [single,ne]
    · have e : w.natAdd 3=v.natAdd 3 ↔ w=v := by
        constructor
        · intro h; apply Fin.ext; have h':=congrArg Fin.val h; simp at h'; omega
        · intro h; rw [h]
      change joinSupport (fun _ : Fin 3 => false) (single v) (w.natAdd 3)=single (v.natAdd 3) (w.natAdd 3)
      simp [single,e]
  · rcases fin_join_cases z with ⟨w,rfl⟩|⟨w,rfl⟩ <;> simp [sparseInputs,pointInput,joinInput,emptyInput]

theorem point_one_step (G : Graph n) (v : Fin n) : IsPoint (inputSet G (pointInput v) 1 0) v := by
  intro z
  rfl

/-- No true incoming edge to any clock state can originate outside the
clock in the actual connected graph. -/
theorem connected_clock_backward (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (u v : Fin (oldN As T+addedN As pad))
    (vc : v.val<3) :
    ((connectedGraph As T pad pos).red u v=true ∨ (connectedGraph As T pad pos).blue u v=true) →
    u.val<3 := by
  intro h
  unfold connectedGraph at h
  rcases fin_join_cases v with ⟨b,rfl⟩|⟨b,rfl⟩
  · rcases fin_join_cases b with ⟨c,rfl⟩|⟨c,rfl⟩
    · rcases fin_join_cases u with ⟨a,rfl⟩|⟨a,rfl⟩
      · rcases fin_join_cases a with ⟨z,rfl⟩|⟨z,rfl⟩
        · simpa using z.isLt
        · simp [sparseGraph,joinGraph] at h
      · simp [toPort_iff] at h
        obtain ⟨i,_,eq⟩ := h
        have he := congrArg Fin.val eq
        simp [actualBridgeData] at he
        have := c.isLt
        omega
    · simp at vc
      omega
  · simp [oldN] at vc
    omega

theorem walk_excludes_clock {G : Graph n} {U : Support n}
    (back : ∀ u v, v.val<3 → (G.red u v=true ∨ G.blue u v=true) → u.val<3)
    (seed : ∀ v, v.val<3 → U v=false)
    {i j : Nat} {v : Fin n} (h : Walk G U i j v) : ¬v.val<3 := by
  induction h with
  | start hv => intro e; rw [seed _ e] at hv; contradiction
  | red _ he ih => exact fun e => ih (back _ _ e (Or.inl he))
  | blue _ he ih => exact fun e => ih (back _ _ e (Or.inr he))

theorem point_excludes_clock {G : Graph n} (v w : Fin n) (hv : 3≤v.val) (hw : w.val<3)
    (back : ∀ u v, v.val<3 → (G.red u v=true ∨ G.blue u v=true) → u.val<3)
    (i j : Nat) : inputSet G (pointInput v) i j w=false := by
  cases h : inputSet G (pointInput v) i j w
  · rfl
  · obtain walk := (inputSet_iff_walk _ _ _ _ _).mp h
    exfalso
    cases walk with
    | red p =>
      apply walk_excludes_clock back _ p hw
      intro z hz
      have ne : z≠v := fun e => by subst z; omega
      simp [pointInput,single,ne]
    | blue p => exact walk_excludes_clock back (fun _ _ => rfl) p hw

theorem connected_main_left_exact (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (i j : Nat) (v : Fin (oldN As T)) :
    inputSet (connectedGraph As T pad pos)
      (connectedInputs As T pad ((0:Fin (oldChannels As T)).castAdd (addedN As pad))) i j
      (v.castAdd (addedN As pad)) =
    inputSet (sparseGraph As T 0) (sparseInputs As T 0 0) i j v := by
  simpa [connectedInputs,connectedGraph] using bridge_input_left_exact (sparseGraph As T 0) (actualBridgeData As T pad pos) (sparseInputs As T 0 0) i j v

theorem connected_main_right_line (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (i j : Nat) (z : Fin (addedN As pad))
    (hit : inputSet (connectedGraph As T pad pos)
      (connectedInputs As T pad ((0:Fin (oldChannels As T)).castAdd (addedN As pad))) i j
      (z.natAdd (oldN As T))=true) :
    z.val=0 ∧ i=j+3 := by
  obtain ⟨hz,i0,eq,h⟩ := bridge_input_right_exit (sparseGraph As T 0)
    (actualBridgeData As T pad pos) (sparseInputs As T 0 0) i j z (by simpa [connectedInputs,connectedGraph] using hit)
  change inputSet (joinGraph clockGraph (nonclock As T 0).graph)
    (joinInput clockInput (nonclock As T 0).input) i0 j ((1:Fin 3).castAdd _) = true at h
  rw [joined_input_left_exact] at h
  have pat := (clock_input_exact i0 j (1:Fin 3)).mp h
  unfold clockPattern at pat
  simp at pat
  omega

theorem connected_main_clock_point_iff (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (i j : Nat) (c : Fin 3) :
    IsPoint (inputSet (connectedGraph As T pad pos)
      (connectedInputs As T pad ((0:Fin (oldChannels As T)).castAdd (addedN As pad))) i j)
      ((c.castAdd (nonclock As T 0).size).castAdd (addedN As pad)) ↔
    IsPoint (inputSet (sparseGraph As T 0) (sparseInputs As T 0 0) i j)
      (c.castAdd (nonclock As T 0).size) := by
  constructor
  · intro h v
    have e := h (v.castAdd (addedN As pad))
    rw [connected_main_left_exact] at e
    have equiv : v.castAdd (addedN As pad)=(c.castAdd (nonclock As T 0).size).castAdd (addedN As pad) ↔
        v=c.castAdd (nonclock As T 0).size := by
      constructor
      · intro eq; apply Fin.ext; have e := congrArg (fun q : Fin (oldN As T+addedN As pad) => q.val) eq; simpa using e
      · intro eq; rw [eq]
    simpa [single,equiv] using e
  · intro h v
    rcases fin_join_cases v with ⟨u,rfl⟩|⟨z,rfl⟩
    · rw [connected_main_left_exact,h u]
      have equiv : u.castAdd (addedN As pad)=(c.castAdd (nonclock As T 0).size).castAdd (addedN As pad) ↔
        u=c.castAdd (nonclock As T 0).size := by
        constructor
        · intro eq; apply Fin.ext; have e := congrArg (fun q : Fin (oldN As T+addedN As pad) => q.val) eq; simpa using e
        · intro eq; rw [eq]
      simp [single,equiv]
    · have ne : z.natAdd (oldN As T)≠(c.castAdd (nonclock As T 0).size).castAdd (addedN As pad) := by
        intro eq
        have hh:=congrArg Fin.val eq
        simp [oldN] at hh
        have := c.isLt
        omega
      simp only [single,ne,decide_false]
      cases hy : inputSet (connectedGraph As T pad pos)
        (connectedInputs As T pad ((0:Fin (oldChannels As T)).castAdd (addedN As pad))) i j (z.natAdd (oldN As T))
      · rfl
      · have e := (connected_main_right_line As T pad pos i j z hy).2
        have pat := ((clock_main_point_iff (nonclock As T 0) c i j).mp h).1
        unfold clockPattern at pat
        omega

/-- Every original/private input and new paid state receives an actual
one-step singleton. No private channel can enter any clock state. -/
theorem connected_old_private (As : List ThetaSpec) (T pad : Nat) (v : Fin (nonclock As T 0).size) :
    connectedInputs As T pad (v.succ.castAdd (addedN As pad)) =
      pointInput ((v.natAdd 3).castAdd (addedN As pad)) := by
  simp only [connectedInputs,Fin.addCases_left]
  rw [old_private_point,joined_point_left]

theorem connected_new_private (As : List ThetaSpec) (T pad : Nat) (z : Fin (addedN As pad)) :
    connectedInputs As T pad (z.natAdd (oldChannels As T))=pointInput (z.natAdd (oldN As T)) := by
  simp [connectedInputs,Fin.addCases_right]

theorem connected_all_states_upper (As : List ThetaSpec) (T pad : Nat) (pos : 0<T)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T) :
    IsReachableIn (connectedGraph As T pad pos) (connectedInputs As T pad)
      (2*(T+thetaPeriod As)+2) := by
  let N := 2*(T+thetaPeriod As)+2
  change IsReachableIn _ _ N
  refine ⟨by simp [N],?_⟩
  intro v
  rcases fin_join_cases v with ⟨u,rfl⟩|⟨z,rfl⟩
  · rcases fin_join_cases u with ⟨c,rfl⟩|⟨u,rfl⟩
    · let d := if c.val=0 then 1 else if c.val=1 then 2 else 0
      have d2 : d≤2 := by dsimp [d]; split; omega; split <;> omega
      obtain ⟨j,jT,jP,all⟩ := theta_crt_bounded As cop inv T d
      have no := (nonclock_at_late_line As T 0 j d d2 jT budget).mpr all
      have pat : clockPattern c (j+d) j := by
        have c3 := c.isLt
        unfold clockPattern
        dsimp [d]
        split
        · omega
        · split <;> omega
      have iso := (clock_main_point_iff (nonclock As T 0) c (j+d) j).mpr ⟨pat,no⟩
      refine ⟨(0:Fin (oldChannels As T)).castAdd (addedN As pad),⟨j+d,by simp [N] <;> omega⟩,
        ⟨j,by simp [N] <;> omega⟩,by simp; omega,by simp; simp [N] <;> omega,?_⟩
      exact (connected_main_clock_point_iff As T pad pos _ _ c).mpr iso
    · refine ⟨u.succ.castAdd (addedN As pad),⟨1,by simp [N] <;> omega⟩,⟨0,by simp [N] <;> omega⟩,
        by change 0<1+0; omega,by change 1+0≤N; simp [N] <;> omega,?_⟩
      rw [connected_old_private]
      exact point_one_step _ _
  · refine ⟨z.natAdd (oldChannels As T),⟨1,by simp [N] <;> omega⟩,⟨0,by simp [N] <;> omega⟩,
        by change 0<1+0; omega,by change 1+0≤N; simp [N] <;> omega,?_⟩
    rw [connected_new_private]
    exact point_one_step _ _

theorem connected_target_lower (As : List ThetaSpec) (T pad N : Nat) (pos : 0<T)
    (cop : PairwiseCoprime As) (inv : SlopesInvertible As)
    (budget : ∀ S∈As, 4*thetaH S.a S.b S.r+8≤T)
    (h : IsReachableIn (connectedGraph As T pad pos) (connectedInputs As T pad) N) :
    2*thetaPeriod As≤N := by
  apply sparse_target_lower As T 0 N cop inv budget
  refine ⟨h.1,?_⟩
  intro v
  rcases fin_join_cases v with ⟨c,rfl⟩|⟨w,rfl⟩
  · let c' := (c.castAdd (nonclock As T 0).size).castAdd (addedN As pad)
    obtain ⟨r,i,j,pay,bd,pt⟩ := h.2 c'
    have c3 : c'.val<3 := c.isLt
    rcases fin_join_cases r with ⟨r,rfl⟩|⟨z,rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r with he|⟨u,he⟩
      · subst r
        exact ⟨0,i,j,pay,bd,(connected_main_clock_point_iff As T pad pos _ _ c).mp pt⟩
      · rw [he,connected_old_private] at pt
        have priv : 3≤((u.natAdd 3).castAdd (addedN As pad)).val := by simp
        have no := point_excludes_clock _ _ priv c3
          (connected_clock_backward As T pad pos) i.val j.val
        have hit := pt.hit
        simp [no] at hit
    · rw [connected_new_private] at pt
      have priv : 3≤(z.natAdd (oldN As T)).val := by simp [oldN]; omega
      have no := point_excludes_clock _ _ priv c3
        (connected_clock_backward As T pad pos) i.val j.val
      have hit := pt.hit
      simp [no] at hit
  · refine ⟨w.succ,⟨1,by have := h.1; omega⟩,⟨0,by omega⟩,by change 0<1+0; omega,by change 1+0≤N; have := h.1; omega,?_⟩
    exact private_one_step (nonclock As T 0) w

end ILR.G2Jan01.Sparse

#print axioms ILR.G2Jan01.Sparse.connected_main_clock_point_iff
#print axioms ILR.G2Jan01.Sparse.connected_all_states_upper
#print axioms ILR.G2Jan01.Sparse.connected_target_lower

