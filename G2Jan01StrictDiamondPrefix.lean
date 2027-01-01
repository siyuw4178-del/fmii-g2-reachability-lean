import G2Jan01StrictRailProps

namespace ILR.G2Jan01.Strict

def D4Normal (r b : Nat) (v : Fin 4) : Prop :=
  (v=0 ∧ r=0 ∧ b=0) ∨ (v=1 ∧ r=1 ∧ b=0) ∨
  (v=2 ∧ r=1 ∧ b=1) ∨ (v=3 ∧ (r=0∨r=2) ∧ b=1)

def D5Normal (r b : Nat) (v : Fin 5) : Prop :=
  (v=0 ∧ r=0 ∧ b=0) ∨ (v=1 ∧ r=1 ∧ b=0) ∨
  (v=2 ∧ r=1 ∧ b=1) ∨ (v=3 ∧ r=2 ∧ b=1) ∨
  (v=4 ∧ (r=0∨r=3) ∧ b=1)

theorem d4_walk_normal {r b : Nat} {v : Fin 4} (w : Walk diamond4 (single 0) r b v) :
    D4Normal r b v := by
  induction w with
  | start h=>
    simp [single] at h
    subst_vars
    simp [D4Normal]
  | @red r b u v w e ih =>
    fin_cases u <;> fin_cases v <;> simp [diamond4,D4Normal] at e ih ⊢ <;> omega
  | @blue r b u v w e ih =>
    fin_cases u <;> fin_cases v <;> simp [diamond4,D4Normal] at e ih ⊢ <;> omega

theorem d5_walk_normal {r b : Nat} {v : Fin 5} (w : Walk diamond5 (single 0) r b v) :
    D5Normal r b v := by
  induction w with
  | start h=>
    simp [single] at h
    subst_vars
    simp [D5Normal]
  | @red r b u v w e ih =>
    fin_cases u <;> fin_cases v <;> simp [diamond5,D5Normal] at e ih ⊢ <;> omega
  | @blue r b u v w e ih =>
    fin_cases u <;> fin_cases v <;> simp [diamond5,D5Normal] at e ih ⊢ <;> omega

theorem d4_prefix_exact (r b : Nat) (v : Fin 4) :
    (∃ p,Trace diamond4 0 p v ∧ redCount p=r ∧ blueCount p=b) ↔ D4Normal r b v := by
  constructor
  · rintro ⟨p,t,rfl,rfl⟩
    exact d4_walk_normal (by simpa using t.to_last_edge_walk (Walk.start (U:=single 0) (by simp [single])))
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rr,rfl⟩)
    · exact ⟨[],.nil _,rfl,rfl⟩
    · exact ⟨[(true,1)],.cons (by decide) (.nil _),rfl,rfl⟩
    · exact ⟨[(true,1),(false,2)],.cons (by decide) (.cons (by decide) (.nil _)),rfl,rfl⟩
    · exact d4_realize r rr

theorem d5_prefix_exact (r b : Nat) (v : Fin 5) :
    (∃ p,Trace diamond5 0 p v ∧ redCount p=r ∧ blueCount p=b) ↔ D5Normal r b v := by
  constructor
  · rintro ⟨p,t,rfl,rfl⟩
    exact d5_walk_normal (by simpa using t.to_last_edge_walk (Walk.start (U:=single 0) (by simp [single])))
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rr,rfl⟩)
    · exact ⟨[],.nil _,rfl,rfl⟩
    · exact ⟨[(true,1)],.cons (by decide) (.nil _),rfl,rfl⟩
    · exact ⟨[(true,1),(false,2)],.cons (by decide) (.cons (by decide) (.nil _)),rfl,rfl⟩
    · exact ⟨[(true,1),(false,2),(true,3)],.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _))),rfl,rfl⟩
    · exact d5_realize r rr

/-- Incoming selector histories contribute any even red offset 2t,
0<=t<=A, while all actual traces inside the component remain literal. -/
def OffsetHit (G : Graph n) (root : Fin n) (A r b : Nat) (v : Fin n) : Prop :=
  ∃ t : Nat,t≤A ∧ ∃ p : List (Step n),Trace G root p v ∧ redCount p+2*t=r ∧ blueCount p=b

theorem d4_offset_iff (A r b : Nat) (v : Fin 4) :
    OffsetHit diamond4 0 A r b v ↔
      ∃ t x : Nat,t≤A ∧ x+2*t=r ∧ D4Normal x b v := by
  constructor
  · rintro ⟨t,ta,p,tp,rp,bp⟩
    exact ⟨t,redCount p,ta,rp,(d4_prefix_exact _ _ _).1 ⟨p,tp,rfl,bp⟩⟩
  · rintro ⟨t,x,ta,eq,norm⟩
    obtain ⟨p,tp,rx,bx⟩ := (d4_prefix_exact x b v).2 norm
    exact ⟨t,ta,p,tp,by omega,bx⟩

theorem d5_offset_iff (A r b : Nat) (v : Fin 5) :
    OffsetHit diamond5 0 A r b v ↔
      ∃ t x : Nat,t≤A ∧ x+2*t=r ∧ D5Normal x b v := by
  constructor
  · rintro ⟨t,ta,p,tp,rp,bp⟩
    exact ⟨t,redCount p,ta,rp,(d5_prefix_exact _ _ _).1 ⟨p,tp,rfl,bp⟩⟩
  · rintro ⟨t,x,ta,eq,norm⟩
    obtain ⟨p,tp,rx,bx⟩ := (d5_prefix_exact x b v).2 norm
    exact ⟨t,ta,p,tp,by omega,bx⟩

theorem d4_offset_blue (A r b : Nat) (v : Fin 4) (h : OffsetHit diamond4 0 A r b v) :
    b≤1 := by
  obtain ⟨t,x,ta,eq,norm⟩ := (d4_offset_iff _ _ _ _).1 h
  unfold D4Normal at norm
  omega

theorem d4_offset_isolates (A : Nat) (v : Fin 4) :
    ∃ r b,b≤1 ∧ ∀ w,OffsetHit diamond4 0 A r b w ↔ w=v := by
  let R : Fin 4→Nat := fun z=>if z=1∨z=2 then 1 else 0
  let B : Fin 4→Nat := fun z=>if z=0∨z=1 then 0 else 1
  refine ⟨R v,B v,by unfold B; split <;> omega,?_⟩
  intro w
  rw [d4_offset_iff]
  constructor
  · rintro ⟨t,x,ta,e,norm⟩
    fin_cases v <;> fin_cases w <;> simp [R,B,D4Normal] at e norm ⊢ <;> omega
  · rintro rfl
    refine ⟨0,R w,Nat.zero_le _,by simp,?_⟩
    fin_cases w <;> simp [R,B,D4Normal]

/-- Terminal long-word penultimate vertex uses its maximal even red
2A+2, while the sink uses red zero. This avoids the same-blue collision. -/
theorem d5_offset_isolates (A : Nat) (v : Fin 5) :
    ∃ r b,b≤1 ∧ ∀ w,OffsetHit diamond5 0 A r b w ↔ w=v := by
  let R : Fin 5→Nat := fun z=>if z=1∨z=2 then 1 else if z=3 then 2*A+2 else 0
  let B : Fin 5→Nat := fun z=>if z=0∨z=1 then 0 else 1
  refine ⟨R v,B v,by unfold B; split <;> omega,?_⟩
  intro w
  rw [d5_offset_iff]
  constructor
  · rintro ⟨t,x,ta,e,norm⟩
    fin_cases v <;> fin_cases w <;> simp [R,B,D5Normal] at e norm ⊢ <;> omega
  · rintro rfl
    fin_cases w
    · exact ⟨0,0,Nat.zero_le _,by simp [R],by simp [B,D5Normal]⟩
    · exact ⟨0,1,Nat.zero_le _,by simp [R],by simp [B,D5Normal]⟩
    · exact ⟨0,1,Nat.zero_le _,by simp [R],by simp [B,D5Normal]⟩
    · exact ⟨A,2,le_rfl,by simp [R]; omega,by simp [B,D5Normal]⟩
    · exact ⟨0,0,Nat.zero_le _,by simp [R],by simp [B,D5Normal]⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.d4_prefix_exact
#print axioms ILR.G2Jan01.Strict.d5_prefix_exact
#print axioms ILR.G2Jan01.Strict.d4_offset_isolates
#print axioms ILR.G2Jan01.Strict.d5_offset_isolates

