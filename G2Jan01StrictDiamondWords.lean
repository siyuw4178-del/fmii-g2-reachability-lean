import G2Jan01StrictBridgeTrace

namespace ILR.G2Jan01.Strict

def diamond4 : Graph 4 :=
  ⟨fun u v=>decide ((u=0 ∧ v=1) ∨ (u=2 ∧ v=3)),
   fun u v=>decide ((u=0 ∧ v=3) ∨ (u=1 ∧ v=2))⟩

def diamond5 : Graph 5 :=
  ⟨fun u v=>decide ((u=0 ∧ v=1) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=4)),
   fun u v=>decide ((u=0 ∧ v=4) ∨ (u=1 ∧ v=2))⟩

theorem trace_start {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (t : Trace G u p v) (ne : u≠v) :
    ∃ c w l,p=(c,w)::l ∧ edge G c u w=true ∧ Trace G w l v := by
  cases t with
  | nil=>exact False.elim (ne rfl)
  | cons he tail=>exact ⟨_,_,_,rfl,he,tail⟩

theorem no_out_trace {G : Graph n} {u v : Fin n} {p : List (Step n)}
    (no : ∀ c w,edge G c u w=false) (t : Trace G u p v) : p=[] := by
  cases t with
  | nil=>rfl
  | cons he tail=>simp [no] at he

theorem d4_start (c : Bool) (v : Fin 4) :
    edge diamond4 c 0 v=true ↔ (c=false∧v=3)∨(c=true∧v=1) := by
  cases c <;> fin_cases v <;> decide

theorem d4_one (c : Bool) (v : Fin 4) :
    edge diamond4 c 1 v=true ↔ c=false∧v=2 := by
  cases c <;> fin_cases v <;> decide

theorem d4_two (c : Bool) (v : Fin 4) :
    edge diamond4 c 2 v=true ↔ c=true∧v=3 := by
  cases c <;> fin_cases v <;> decide

theorem d4_sink_no (c : Bool) (v : Fin 4) : edge diamond4 c 3 v=false := by
  cases c <;> fin_cases v <;> decide

theorem d5_start (c : Bool) (v : Fin 5) :
    edge diamond5 c 0 v=true ↔ (c=false∧v=4)∨(c=true∧v=1) := by
  cases c <;> fin_cases v <;> decide

theorem d5_one (c : Bool) (v : Fin 5) :
    edge diamond5 c 1 v=true ↔ c=false∧v=2 := by
  cases c <;> fin_cases v <;> decide

theorem d5_two (c : Bool) (v : Fin 5) :
    edge diamond5 c 2 v=true ↔ c=true∧v=3 := by
  cases c <;> fin_cases v <;> decide

theorem d5_three (c : Bool) (v : Fin 5) :
    edge diamond5 c 3 v=true ↔ c=true∧v=4 := by
  cases c <;> fin_cases v <;> decide

theorem d5_sink_no (c : Bool) (v : Fin 5) : edge diamond5 c 4 v=false := by
  cases c <;> fin_cases v <;> decide

/-- Exactly the real two path words B and RBR from root to sink. -/
theorem d4_words (p : List (Step 4)) :
    Trace diamond4 0 p 3 ↔ p=[(false,3)] ∨ p=[(true,1),(false,2),(true,3)] := by
  constructor
  · intro t
    obtain ⟨c,v,l,eq,he,tail⟩ := trace_start t (by decide)
    rcases (d4_start c v).1 he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by rw [eq,no_out_trace d4_sink_no tail])
    · obtain ⟨c,w,ll,e,hw,tl⟩ := trace_start tail (by decide)
      obtain ⟨rfl,rfl⟩ := (d4_one c w).1 hw
      obtain ⟨c,z,lll,f,hz,tt⟩ := trace_start tl (by decide)
      obtain ⟨rfl,rfl⟩ := (d4_two c z).1 hz
      exact Or.inr (by rw [eq,e,f,no_out_trace d4_sink_no tt])
  · rintro (rfl|rfl)
    · exact .cons (by decide) (.nil _)
    · exact .cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _)))

/-- Exactly the real two path words B and RBRR from terminal block source
to terminal sink. -/
theorem d5_words (p : List (Step 5)) :
    Trace diamond5 0 p 4 ↔ p=[(false,4)] ∨ p=[(true,1),(false,2),(true,3),(true,4)] := by
  constructor
  · intro t
    obtain ⟨c,v,l,eq,he,tail⟩ := trace_start t (by decide)
    rcases (d5_start c v).1 he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by rw [eq,no_out_trace d5_sink_no tail])
    · obtain ⟨c,w,ll,e,hw,tl⟩ := trace_start tail (by decide)
      obtain ⟨rfl,rfl⟩ := (d5_one c w).1 hw
      obtain ⟨c,z,lll,f,hz,tt⟩ := trace_start tl (by decide)
      obtain ⟨rfl,rfl⟩ := (d5_two c z).1 hz
      obtain ⟨c,w,llll,g,hw,last⟩ := trace_start tt (by decide)
      obtain ⟨rfl,rfl⟩ := (d5_three c w).1 hw
      exact Or.inr (by rw [eq,e,f,g,no_out_trace d5_sink_no last])
  · rintro (rfl|rfl)
    · exact .cons (by decide) (.nil _)
    · exact .cons (by decide) (.cons (by decide) (.cons (by decide) (.cons (by decide) (.nil _))))

theorem d4_counts {p : List (Step 4)} (t : Trace diamond4 0 p 3) :
    blueCount p=1 ∧ (redCount p=0 ∨ redCount p=2) := by
  rcases (d4_words p).1 t with rfl|rfl <;> decide

theorem d5_counts {p : List (Step 5)} (t : Trace diamond5 0 p 4) :
    blueCount p=1 ∧ (redCount p=0 ∨ redCount p=3) := by
  rcases (d5_words p).1 t with rfl|rfl <;> decide

theorem d4_realize (r : Nat) (hr : r=0∨r=2) :
    ∃ p,Trace diamond4 0 p 3∧redCount p=r∧blueCount p=1 := by
  rcases hr with rfl|rfl
  · exact ⟨_,(d4_words _).2 (Or.inl rfl),rfl,rfl⟩
  · exact ⟨_,(d4_words _).2 (Or.inr rfl),rfl,rfl⟩

theorem d5_realize (r : Nat) (hr : r=0∨r=3) :
    ∃ p,Trace diamond5 0 p 4∧redCount p=r∧blueCount p=1 := by
  rcases hr with rfl|rfl
  · exact ⟨_,(d5_words _).2 (Or.inl rfl),rfl,rfl⟩
  · exact ⟨_,(d5_words _).2 (Or.inr rfl),rfl,rfl⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.d4_words
#print axioms ILR.G2Jan01.Strict.d5_words
#print axioms ILR.G2Jan01.Strict.d4_realize
#print axioms ILR.G2Jan01.Strict.d5_realize

