import G2Jan01LongClockCore

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
variable {m : Nat} {S : Spec m} {d pad : Nat}

def MainInfo (i j : Nat) : Node S d pad→Prop
  | .clock v => ∃ t : Nat, i=1+d*t+min v.val d ∧ j=d*t+(v.val-d)
  | .target => ∃ t : Nat, i=1+d*t ∧ j=1+d*t
  | .pre v => i=v.val+1-Dlead d ∧ j=min (v.val+1) (Dlead d)
  | .mask v => i=v.val ∧ j=1
  | .feed v => i=Dlead d+v.val ∧ j=Dlead d+1
  | .petal k v => ∃ a b, i=Dlead d+a ∧ j=Dlead d+b ∧ PaidPetal S k v a b
  | .pad _ => False

/-- Exact necessary coordinates of every real main-channel endpoint.
Old paid petal data is reused after the real (D,D) prelude. -/
theorem main_sound (dp : 0<d) {i j : Nat} {v : Node S d pad} (p : Path none i j v) :
    MainInfo i j v := by
  induction p with
  | @startRed v h =>
    cases v <;> simp [RedStart] at h
    rename_i v
    refine ⟨0,?_,?_⟩ <;> simp [h]
  | @startBlue v h =>
    cases v <;> simp [BlueStart] at h <;> simp [MainInfo,h,Dlead] <;> omega
  | @red i j u v path e ih =>
    cases u <;> cases v <;> simp [RedArc] at e
    · rename_i u v
      obtain ⟨t,hi,hj⟩ := ih
      have ev : v.val≤d := by omega
      have eu : u.val≤d := by omega
      exact ⟨t,by simp [hi,Nat.min_eq_left ev,Nat.min_eq_left eu]; omega,
        by simp [hj,Nat.sub_eq_zero_of_le ev,Nat.sub_eq_zero_of_le eu]⟩
    · rename_i u v
      have h := ih
      change i=u.val+1-Dlead d ∧ j=min (u.val+1) (Dlead d) at h
      have hdu : Dlead d≤u.val+1 := by simp [Dlead]; omega
      have hdv : Dlead d≤v.val+1 := by simp [Dlead]; omega
      rw [Nat.min_eq_right hdu] at h
      rw [MainInfo,Nat.min_eq_right hdv]
      omega
    · rename_i u v
      have h := ih
      simp [MainInfo] at h ⊢
      omega
    · rename_i u v
      simp [MainInfo] at ih ⊢
      omega
    · rename_i x k v
      simp only [MainInfo] at ih ⊢
      exact ⟨x.val+1,1,by omega,ih.2,x,v,0,0,e,by omega,by omega,.start (by simp [single])⟩
    · rename_i k u l v
      obtain ⟨z,ez,edge⟩ := e
      have hk : l=k := by cases ez; assumption
      subst l
      have he : v=z := by cases ez; exact eq_of_heq (by assumption : HEq v z)
      subst v
      obtain ⟨a,b,hi,hj,x,entry,c,e,ok,eqi,eqj,trail⟩ := ih
      exact ⟨a+1,b,by omega,hj,x,entry,c+1,e,ok,by omega,eqj,.red trail edge⟩
  | @blue i j u v path e ih =>
    cases u <;> cases v <;> simp [BlueArc] at e
    · rename_i u v
      obtain ⟨t,hi,hj⟩ := ih
      rcases e with ⟨du,⟨next,ev⟩|⟨wrap,ev⟩⟩
      · have dv : d≤v.val := by omega
        exact ⟨t,by simp [hi,Nat.min_eq_right du,Nat.min_eq_right dv],
          by simp [hj]; omega⟩
      · refine ⟨t+1,?_,?_⟩ <;> simp [hi,hj,ev,Nat.min_eq_right du,Nat.mul_add] <;> omega
    · rename_i u
      obtain ⟨t,hi,hj⟩ := ih
      exact ⟨t,by simpa [e] using hi,by simp [hj,e]; omega⟩
    · rename_i u v
      have h := ih
      change i=u.val+1-Dlead d ∧ j=min (u.val+1) (Dlead d) at h
      have hu : u.val+1≤Dlead d := by simp [Dlead]; omega
      have hv : v.val+1≤Dlead d := by simp [Dlead]; omega
      rw [Nat.min_eq_left hu] at h
      rw [MainInfo,Nat.min_eq_left hv]
      omega
    · rename_i u v
      have h := ih
      change i=u.val+1-Dlead d ∧ j=min (u.val+1) (Dlead d) at h
      simp [MainInfo,e.2]
      have hp : Dlead d≤u.val+1 := by omega
      simp [Nat.min_eq_right hp] at h
      omega
    · rename_i k u l v
      obtain ⟨z,ez,edge⟩ := e
      have hk : l=k := by cases ez; assumption
      subst l
      have he : v=z := by cases ez; exact eq_of_heq (by assumption : HEq v z)
      subst v
      obtain ⟨a,b,hi,hj,x,entry,c,e,ok,eqi,eqj,trail⟩ := ih
      exact ⟨a,b+1,hi,by omega,x,entry,c,e+1,ok,eqi,by omega,.blue trail edge⟩

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.main_sound

