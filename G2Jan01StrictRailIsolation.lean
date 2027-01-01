import G2Jan01StrictDiamondPrefix

namespace ILR.G2Jan01.Strict
open Sparse

theorem rail_left_offset (k A r b : Nat) (v : Fin 4) :
    OffsetHit (diamondRail (k+1)) (railRoot (k+1)) A r b (v.castAdd (railN k)) ↔
      OffsetHit diamond4 0 A r b v := by
  constructor
  · rintro ⟨t,ta,p,tr,rp,bp⟩
    rw [rail_root_succ] at tr
    change Trace (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false)
      ((0:Fin 4).castAdd (railN k)) p (v.castAdd (railN k)) at tr
    rcases bridge_trace_cases tr with ⟨x,y,l,hx,hy,e,tl⟩|
      ⟨x,y,l,hx,hy,e,tl⟩|⟨x,y,l,q,hx,hy,e,tl,tq⟩
    · have ex : x=(0:Fin 4) := by simpa using hx.symm
      have ey : y=v := by simpa using hy.symm
      subst x
      subst y
      rw [e,red_liftL] at rp
      rw [e,blue_liftL] at bp
      exact ⟨t,ta,l,tl,rp,bp⟩
    · exact False.elim (left_right_ne _ _ hx)
    · exact False.elim (left_right_ne _ _ hy)
  · rintro ⟨t,ta,l,tl,rl,bl⟩
    refine ⟨t,ta,l.map (liftL (railN k)),?_⟩
    rw [rail_root_succ]
    exact ⟨lift_trace_left (H:=diamondRail k) (a:=3) (b:=railRoot k) (red:=false) tl,
      by rw [red_liftL]; exact rl,by rw [blue_liftL]; exact bl⟩

theorem rail_right_offset (k A r b : Nat) (v : Fin (railN k)) :
    OffsetHit (diamondRail (k+1)) (railRoot (k+1)) A r b (v.natAdd 4) ↔
      ∃ z : Nat,b=z+2 ∧ OffsetHit (diamondRail k) (railRoot k) (A+1) r z v := by
  constructor
  · rintro ⟨t,ta,p,tr,rp,bp⟩
    rw [rail_root_succ] at tr
    change Trace (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false)
      ((0:Fin 4).castAdd (railN k)) p (v.natAdd 4) at tr
    obtain ⟨l,q,tl,tq,rc,bc⟩ := bridge_trace_counts tr
    obtain ⟨lb,lr⟩ := d4_counts tl
    refine ⟨blueCount q,by simp at bc; omega,?_⟩
    rcases lr with h|h
    · exact ⟨t,by omega,q,tq,by simp at rc; omega,rfl⟩
    · exact ⟨t+1,by omega,q,tq,by simp at rc; omega,rfl⟩
  · rintro ⟨z,bb,t,ta,q,tq,rq,bq⟩
    have existsLeft : ∃ (s x : Nat),s≤A ∧ (x=0∨x=2) ∧ x+2*s=2*t := by
      by_cases zero : t=0
      · exact ⟨0,0,Nat.zero_le _,Or.inl rfl,by omega⟩
      · exact ⟨t-1,2,by omega,Or.inr rfl,by omega⟩
    obtain ⟨s,x,sa,xx,er⟩ := existsLeft
    obtain ⟨l,tl,rl,bl⟩ := d4_realize x xx
    let p := l.map (liftL (railN k))++[(false,(railRoot k).natAdd 4)]++q.map (liftR 4)
    refine ⟨s,sa,p,?_⟩
    rw [rail_root_succ]
    refine ⟨bridge_trace_assemble (G:=diamond4) (H:=diamondRail k) (a:=3)
      (b:=railRoot k) (red:=false) tl tq,?_⟩
    simp [p,redCount,blueCount,rl,bl,bq]
    omega

/-- All actual physical selector-rail states have an isolating cell
even in the presence of any even red offsets 0,2,...,2A on entry.
The competing traces in this claim are *all* traces inside the same
entire rail. Each blue bridge shifts to a new two-level band, making
the left block and right remainder mutually exclusive. -/
theorem rail_every_state_offset_isolated (k A : Nat) (v : Fin (railN k)) :
    ∃ r b,∀ w,OffsetHit (diamondRail k) (railRoot k) A r b w ↔ w=v := by
  induction k generalizing A with
  | zero =>
    obtain ⟨r,b,_,h⟩ := d5_offset_isolates A v
    exact ⟨r,b,h⟩
  | succ k ih =>
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · obtain ⟨r,b,bb,iso⟩ := d4_offset_isolates A v
      refine ⟨r,b,?_⟩
      intro w
      rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
      · rw [rail_left_offset,iso]
        constructor
        · intro e; exact congrArg (Fin.castAdd (railN k)) e
        · intro e; exact (leftEmb 4 (railN k)).injective e
      · rw [rail_right_offset]
        constructor
        · rintro ⟨z,e,_⟩
          omega
        · intro no
          exact False.elim (right_left_ne _ _ no)
    · obtain ⟨r,b,iso⟩ := ih (A+1) v
      refine ⟨r,b+2,?_⟩
      intro w
      rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
      · rw [rail_left_offset]
        constructor
        · intro hit
          have bb := d4_offset_blue A r (b+2) w hit
          omega
        · intro no
          exact False.elim (left_right_ne _ _ no)
      · rw [rail_right_offset]
        constructor
        · rintro ⟨z,e,hit⟩
          have ze : z=b := by omega
          subst z
          exact congrArg (Fin.natAdd 4) ((iso w).1 hit)
        · intro e
          have ew : w=v := (rightEmb 4 (railN k)).injective e
          exact ⟨b,rfl,(iso w).2 ew⟩

theorem rail_actual_state_isolated (k : Nat) (v : Fin (railN k)) :
    ∃ r b,∀ w,(∃ p,Trace (diamondRail k) (railRoot k) p w ∧
      redCount p=r ∧ blueCount p=b) ↔ w=v := by
  obtain ⟨r,b,h⟩ := rail_every_state_offset_isolated k 0 v
  refine ⟨r,b,?_⟩
  intro w
  constructor
  · rintro ⟨p,t,rp,bp⟩
    exact (h w).1 ⟨0,le_rfl,p,t,by simpa using rp,bp⟩
  · intro e
    obtain ⟨s,ss,p,t,rp,bp⟩ := (h w).2 e
    have z : s=0 := by omega
    exact ⟨p,t,by simpa [z] using rp,bp⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.rail_left_offset
#print axioms ILR.G2Jan01.Strict.rail_right_offset
#print axioms ILR.G2Jan01.Strict.rail_every_state_offset_isolated
#print axioms ILR.G2Jan01.Strict.rail_actual_state_isolated

