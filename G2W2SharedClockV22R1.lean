import G2W2SharedInputV22R1

/-! W2 §2.2: exact clock and feeder coordinates, and the real all-state
decision reduces to the one original clock target, not to an abstract
reachability condition. All other states possess actual point witnesses
of length at most two. -/
namespace ILR.G2W2SharedV22

variable {m : Nat} {D : Spec m}

def MainEarlyInfo (i j : Nat) : State D→Prop
  | .clock0 => i=j+1
  | .clock1 => i=j+2
  | .target => i=j ∧ 0<j
  | .feed x => i=x.val ∧ j=1
  | .mask _ | .petal _ _ => 0<j

theorem main_early {i j : Nat} {v : State D} (p : Paths none i j v) : MainEarlyInfo i j v := by
  induction p with
  | @startRed u h =>
    have e : u=.clock0 := h
    subst u
    rfl
  | startBlue h =>
    rcases h with ⟨x,zero,rfl⟩|⟨x,_,rfl⟩
    · exact ⟨zero.symm,rfl⟩
    · exact Nat.zero_lt_succ 0
  | @red i j u v _ e ih =>
    cases u <;> cases v <;> simp_all [RedArc,MainEarlyInfo] <;> omega
  | @blue i j u v _ e ih =>
    cases u <;> cases v <;> simp_all [BlueArc,MainEarlyInfo] <;> omega

theorem clock0_paths (D : Spec m) (t : Nat) : Paths (none : Option (State D)) (t+1) t .clock0 := by
  induction t with
  | zero => exact .startRed rfl
  | succ t ih => exact .blue (Paths.red (v:=.clock1) ih True.intro) True.intro

theorem clock1_paths (D : Spec m) (t : Nat) : Paths (none : Option (State D)) (t+2) t .clock1 :=
  .red (clock0_paths D t) True.intro

theorem target_paths (D : Spec m) (t : Nat) : Paths (none : Option (State D)) (t+1) (t+1) .target :=
  .blue (clock0_paths D t) True.intro

theorem target_coordinates (D : Spec m) (i j : Nat) :
    inputSet (graph D) (inputs D 0) i j (index D .target)=true ↔ i=j ∧ 0<j := by
  rw [main_exact]
  constructor
  · exact main_early
  · rintro ⟨eq,pos⟩
    subst i
    cases j with
    | zero => omega
    | succ t => exact target_paths D t

private theorem feeder_paths (D : Spec m) (x : Nat) (h : x<D.A) :
    Paths (none : Option (State D)) x 1 (.feed ⟨x,h⟩) := by
  induction x with
  | zero => exact .startBlue (.inl ⟨⟨0,h⟩,rfl,rfl⟩)
  | succ x ih => exact .red (ih (by omega)) (by rfl)

theorem feeder_coordinates (D : Spec m) (i j : Nat) (x : Fin D.A) :
    inputSet (graph D) (inputs D 0) i j (index D (.feed x))=true ↔ i=x.val ∧ j=1 := by
  rw [main_exact]
  constructor
  · exact main_early
  · rintro ⟨rfl,rfl⟩
    cases x with
    | mk v p => exact feeder_paths D v p

private theorem early_one_only {v : State D} (p : Paths none 1 0 v) : v=.clock0 := by
  have inf := main_early p
  cases v <;> simp [MainEarlyInfo] at inf ⊢

private theorem early_two_only {v : State D} (p : Paths none 2 0 v) : v=.clock1 := by
  have inf := main_early p
  cases v <;> simp [MainEarlyInfo] at inf ⊢

theorem clock0_atom (D : Spec m) :
    IsPoint (inputSet (graph D) (inputs D 0) 1 0) (index D .clock0) := by
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [input_exact,channel,Fin.cases_zero,single,decide_eq_true_eq]
  constructor
  · intro p
    exact decode_inj D ((early_one_only p).trans (decode_index D _).symm)
  · rintro rfl
    simpa only [decode_index] using clock0_paths D 0

theorem clock1_atom (D : Spec m) :
    IsPoint (inputSet (graph D) (inputs D 0) 2 0) (index D .clock1) := by
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [input_exact,channel,Fin.cases_zero,single,decide_eq_true_eq]
  constructor
  · intro p
    exact decode_inj D ((early_two_only p).trans (decode_index D _).symm)
  · rintro rfl
    simpa only [decode_index] using clock1_paths D 0

theorem non_target_atoms (D : Spec m) (v : State D) (ne : v≠.target) :
    ∃ (c : Fin (cost D+1)) (i j : Nat), 0<i+j ∧ i+j≤2 ∧
      IsPoint (inputSet (graph D) (inputs D c) i j) (index D v) := by
  cases v with
  | clock0 => exact ⟨0,1,0,by omega,by omega,clock0_atom D⟩
  | clock1 => exact ⟨0,2,0,by omega,by omega,clock1_atom D⟩
  | target => exact (ne rfl).elim
  | feed x => exact ⟨(index D (.feed x)).succ,1,0,by omega,by omega,private_atoms D (.feed x) True.intro⟩
  | mask x => exact ⟨(index D (.mask x)).succ,1,0,by omega,by omega,private_atoms D (.mask x) True.intro⟩
  | petal k v => exact ⟨(index D (.petal k v)).succ,1,0,by omega,by omega,
      private_atoms D (.petal k v) True.intro⟩

theorem actual_all_state_cut (D : Spec m) (N : Nat) (hn : 2≤N) :
    IsReachableIn (graph D) (inputs D) N ↔
      ∃ j, 0<j ∧ j+j≤N ∧ IsPoint (inputSet (graph D) (inputs D 0) j j) (index D .target) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨k,i,j,_,lim,p⟩ := h (index D .target)
    have k0 : k=0 := by
      by_cases e : k=0
      · exact e
      · exact (no_private_target D k e i.val j.val p.hit).elim
    subst k
    obtain ⟨eq,pos⟩ := (target_coordinates D i.val j.val).mp p.hit
    exact ⟨j.val,pos,by omega,by simpa only [eq] using p⟩
  · rintro ⟨j,pos,lim,pt⟩
    refine ⟨by omega,?_⟩
    intro v
    by_cases e : v=index D .target
    · subst v
      exact ⟨0,⟨j,by omega⟩,⟨j,by omega⟩,by change 0<j+j; omega,lim,pt⟩
    · have eq : index D (decode D v)=v := decode_inj D (decode_index D _)
      have hv : decode D v≠.target := by
        intro eqv
        exact e (decode_inj D (eqv.trans (decode_index D _).symm))
      obtain ⟨k,a,b,apos,sz,q⟩ := non_target_atoms D (decode D v) hv
      exact ⟨k,⟨a,by omega⟩,⟨b,by omega⟩,apos,by change a+b≤N; omega,eq ▸ q⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.target_coordinates
#print axioms ILR.G2W2SharedV22.feeder_coordinates
#print axioms ILR.G2W2SharedV22.clock0_atom
#print axioms ILR.G2W2SharedV22.clock1_atom
#print axioms ILR.G2W2SharedV22.non_target_atoms
#print axioms ILR.G2W2SharedV22.actual_all_state_cut
