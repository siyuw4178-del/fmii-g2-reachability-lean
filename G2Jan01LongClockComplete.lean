import G2Jan01LongClockSound

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
variable {m : Nat} {S : Spec m} {d pad : Nat}

def zeroClock (dp : 0<d) : Node S d pad := .clock ⟨0,by omega⟩
def lastClock (dp : 0<d) : Fin (2*d) := ⟨2*d-1,by omega⟩

theorem clock_prefix (dp : 0<d) (t : Nat)
    (h : Path (none : Option (Node S d pad)) (1+d*t) (d*t) (zeroClock dp))
    (v : Fin (2*d)) :
    Path (none : Option (Node S d pad)) (1+d*t+min v.val d) (d*t+(v.val-d)) (.clock v) := by
  have all : ∀ l : Nat, ∀ hl : l<2*d,
      Path (none : Option (Node S d pad)) (1+d*t+min l d) (d*t+(l-d)) (.clock ⟨l,hl⟩) := by
    intro l
    induction l with
    | zero => intro hl; simpa [zeroClock] using h
    | succ l ih =>
      intro hl
      have hu : l<2*d := by omega
      have p := ih hu
      by_cases hr : l<d
      · have hld : l≤d := by omega
        have hsd : l+1≤d := by omega
        have arc : RedArc (.clock (⟨l,hu⟩ : Fin (2*d)) : Node S d pad) (.clock ⟨l+1,hl⟩) := ⟨hr,rfl⟩
        have q := Path.red p arc
        simpa [Nat.min_eq_left hld,Nat.min_eq_left hsd,Nat.sub_eq_zero_of_le hld,
          Nat.sub_eq_zero_of_le hsd,Nat.add_assoc] using q
      · have hld : d≤l := by omega
        have hsd : d≤l+1 := by omega
        have arc : BlueArc (.clock (⟨l,hu⟩ : Fin (2*d)) : Node S d pad) (.clock ⟨l+1,hl⟩) :=
          ⟨hld,Or.inl ⟨hl,rfl⟩⟩
        have q := Path.blue p arc
        rw [Nat.min_eq_right hsd]
        have eq : d*t+(l-d)+1=d*t+(l+1-d) := by omega
        simpa [Nat.min_eq_right hld,eq] using q
  exact all v.val v.isLt

theorem clock_laps (dp : 0<d) (t : Nat) :
    Path (none : Option (Node S d pad)) (1+d*t) (d*t) (zeroClock dp) := by
  induction t with
  | zero => simpa [zeroClock] using (Path.startRed (c := (none : Option (Node S d pad))) (v := zeroClock dp) (by simp [RedStart,zeroClock]))
  | succ t ih =>
    let v := lastClock dp
    have p := clock_prefix dp t ih v
    have arc : BlueArc (.clock v : Node S d pad) (zeroClock dp) := by
      change d≤v.val ∧ ((v.val+1<2*d ∧ 0=v.val+1) ∨ (v.val+1=2*d ∧ 0=0))
      simp [v,lastClock]
      omega
    have q := Path.blue p arc
    have hv : d≤v.val := by dsimp [v,lastClock]; omega
    have er : 1+d*(t+1)=1+d*t+d := by simp [Nat.mul_add,Nat.add_assoc]
    have eb : d*t+(v.val-d)+1=d*(t+1) := by simp [Nat.mul_add,v,lastClock]; omega
    rw [er,←eb]
    simpa [Nat.min_eq_right hv] using q

theorem pre_path (v : Fin (2*Dlead d)) :
    Path (none : Option (Node S d pad)) (v.val+1-Dlead d) (min (v.val+1) (Dlead d)) (.pre v) := by
  have Dp : 0<Dlead d := by simp [Dlead]
  have all : ∀ l : Nat, ∀ hl : l<2*Dlead d,
      Path (none : Option (Node S d pad)) (l+1-Dlead d) (min (l+1) (Dlead d)) (.pre ⟨l,hl⟩) := by
    intro l
    induction l with
    | zero =>
      intro hl
      have e : (1:Nat)-Dlead d=0 := by omega
      have f : min 1 (Dlead d)=1 := Nat.min_eq_left (by omega)
      rw [e,f]
      exact .startBlue rfl
    | succ l ih =>
      intro hl
      have hu : l<2*Dlead d := by omega
      have p := ih hu
      by_cases hb : l+1<Dlead d
      · have h1 : l+1≤Dlead d := by omega
        have h2 : l+1+1≤Dlead d := by omega
        have arc : BlueArc (.pre (⟨l,hu⟩ : Fin (2*Dlead d)) : Node S d pad) (.pre ⟨l+1,hl⟩) := ⟨hb,rfl⟩
        have q := Path.blue p arc
        simpa [Nat.min_eq_left h1,Nat.min_eq_left h2,Nat.sub_eq_zero_of_le h1,Nat.sub_eq_zero_of_le h2] using q
      · have h1 : Dlead d≤l+1 := by omega
        have h2 : Dlead d≤l+1+1 := by omega
        have arc : RedArc (.pre (⟨l,hu⟩ : Fin (2*Dlead d)) : Node S d pad) (.pre ⟨l+1,hl⟩) := ⟨h1,rfl⟩
        have q := Path.red p arc
        have eq : l+1-Dlead d+1=l+1+1-Dlead d := by omega
        simpa [Nat.min_eq_right h1,Nat.min_eq_right h2,eq] using q
  exact all v.val v.isLt

theorem mask_path (v : Fin 2) : Path (none : Option (Node S d pad)) v.val 1 (.mask v) := by
  have hv := v.isLt
  have p : Path (none : Option (Node S d pad)) 0 1 (.mask (0:Fin 2)) := .startBlue rfl
  by_cases e : v.val=0
  · have he : v=0 := Fin.ext e
    subst v
    exact p
  · have he : v=1 := Fin.ext (by omega)
    subst v
    exact .red p ⟨rfl,rfl⟩

theorem feed_path (v : Fin S.A) :
    Path (none : Option (Node S d pad)) (Dlead d+v.val) (Dlead d+1) (.feed v) := by
  have Dp : 0<Dlead d := by simp [Dlead]
  have all : ∀ l : Nat, ∀ h : l<S.A,
      Path (none : Option (Node S d pad)) (Dlead d+l) (Dlead d+1) (.feed ⟨l,h⟩) := by
    intro l
    induction l with
    | zero =>
      intro hl
      let z : Fin (2*Dlead d) := ⟨2*Dlead d-1,by omega⟩
      have p := pre_path (S:=S) (pad:=pad) z
      have hr : z.val+1-Dlead d=Dlead d := by dsimp [z]; omega
      have hb : min (z.val+1) (Dlead d)=Dlead d := by apply Nat.min_eq_right; dsimp [z]; omega
      rw [hr,hb] at p
      exact .blue p ⟨by dsimp [z]; omega,rfl⟩
    | succ l ih =>
      intro hl
      exact .red (ih (by omega)) rfl
  exact all v.val v.isLt

theorem attach_petal {k : Fin m} {u v : Fin (sizePetal S k)} {i j a b : Nat}
    (start : Path (none : Option (Node S d pad)) i j (.petal k u))
    (h : Walk (graphPetal S k) (single u) a b v) :
    Path (none : Option (Node S d pad)) (i+a) (j+b) (.petal k v) := by
  induction h with
  | @start x hx =>
    have e : x=u := by simpa [single] using hx
    subst x
    simpa using start
  | red _ e ih => rw [←Nat.add_assoc]; exact .red ih ⟨_,rfl,e⟩
  | blue _ e ih => rw [←Nat.add_assoc]; exact .blue ih ⟨_,rfl,e⟩

theorem main_complete (dp : 0<d) {i j : Nat} {v : Node S d pad} (h : MainInfo i j v) :
    Path none i j v := by
  cases v with
  | clock v =>
    obtain ⟨t,rfl,rfl⟩ := h
    exact clock_prefix dp t (clock_laps dp t) v
  | target =>
    obtain ⟨t,rfl,rfl⟩ := h
    have p := clock_laps (S:=S) (pad:=pad) dp t
    have arc : BlueArc (zeroClock dp : Node S d pad) .target := rfl
    have h := Path.blue p arc
    simpa [Nat.add_comm] using h
  | pre v =>
    obtain ⟨rfl,rfl⟩ := h
    exact pre_path v
  | mask v =>
    obtain ⟨rfl,rfl⟩ := h
    exact mask_path v
  | feed v =>
    obtain ⟨rfl,rfl⟩ := h
    exact feed_path v
  | pad v => exact False.elim h
  | petal k v =>
    obtain ⟨a,b,rfl,rfl,x,e,c,f,ok,eqi,eqj,walk⟩ := h
    have p := feed_path (S:=S) (d:=d) (pad:=pad) x
    have q : Path (none : Option (Node S d pad)) (Dlead d+x.val+1) (Dlead d+1) (.petal k e) := .red p ok
    have out := attach_petal q walk
    rw [eqi,eqj]
    convert out using 1 <;> omega

/-- True original graph main-column exact full support, with the old
paid petal predicate shifted by the actual finite prelude. -/
theorem main_support_exact (dp : 0<d) (i j : Nat) (v : Node S d pad) :
    inputSet (graph S d pad) (inputs S d pad 0) i j (encode v)=true ↔ MainInfo i j v := by
  rw [main_exact]
  exact ⟨main_sound dp,main_complete dp⟩

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.clock_laps
#print axioms ILR.G2Jan01.LongClock.pre_path
#print axioms ILR.G2Jan01.LongClock.feed_path
#print axioms ILR.G2Jan01.LongClock.main_support_exact

