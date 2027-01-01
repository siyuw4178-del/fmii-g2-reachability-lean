import Lean

/-!
G1 W1 (strongly connected graph lower construction), exact eight-control clock.
Sections below establish the actual walk semantics; formal state-budget transport
must use a bijection before quoting a theorem about ILR.Graph (8 + sum q).
-/
namespace ILR.G1Clock

inductive Vertex (q : Fin r → Nat) where
  | a | b | c | s | z | guard | h | w
  | phase (bank : Fin r) (slot : Fin (q bank))
  deriving DecidableEq

variable {r : Nat} {q : Fin r → Nat}

def slot (q : Fin r → Nat) (bank : Fin r) (k : Nat) (pos : 0 < q bank) : Fin (q bank) :=
  ⟨k % q bank,Nat.mod_lt _ pos⟩

def next (t : Fin d) : Fin d :=
  ⟨(t.val+1)%d,Nat.mod_lt _ (by have := t.isLt; omega)⟩

theorem next_slot (bank : Fin r) (k : Nat) (pos : 0 < q bank) :
    next (slot q bank k pos) = slot q bank (k+1) pos := by
  apply Fin.ext
  change (k % q bank + 1) % q bank = (k+1) % q bank
  rw [Nat.mod_add_mod]

theorem slot_forbidden_iff {k d : Nat} (hd : 0<d) :
    k % d + 1 = d ↔ d ∣ k+1 := by
  constructor
  · intro eq
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← Nat.mod_add_mod, eq, Nat.mod_self]
  · intro div
    have hm := Nat.dvd_iff_mod_eq_zero.mp div
    rw [← Nat.mod_add_mod] at hm
    have lt := Nat.mod_lt k hd
    by_cases small : k % d + 1 < d
    · rw [Nat.mod_eq_of_lt small] at hm
      omega
    · omega

inductive Red (q : Fin r → Nat) : Vertex q → Vertex q → Prop where
  | bc : Red q .b .c
  | cc : Red q .c .c
  | gw : Red q .guard .w
  | az : Red q .a .z
  | start (i : Fin r) (hi : 0<q i) : Red q .z (.phase i ⟨0,hi⟩)
  | advance (i : Fin r) (t : Fin (q i)) : Red q (.phase i t) (.phase i (next t))

inductive Blue (q : Fin r → Nat) : Vertex q → Vertex q → Prop where
  | ab : Blue q .a .b
  | cs : Blue q .c .s
  | sa : Blue q .s .a
  | bg : Blue q .b .guard
  | wa : Blue q .w .a
  | exit (i : Fin r) (t : Fin (q i)) :
      t.val+1 ≠ q i → Blue q (.phase i t) .h
  | hw : Blue q .h .w

inductive Walk (q : Fin r → Nat) (seed : Vertex q) :
    Nat → Nat → Vertex q → Prop where
  | init : Walk q seed 0 0 seed
  | red {i j u v} : Walk q seed i j u → Red q u v → Walk q seed (i+1) j v
  | blue {i j u v} : Walk q seed i j u → Blue q u v → Walk q seed i (j+1) v

variable {u v seed : Vertex q} {i j : Nat}

/-- Actual red phase word from the splitter: one entering edge, then k
advances. No synthetic clocks or arithmetic fragments are admitted. -/
theorem enterPhase (p : Walk q seed i j .z) (bank : Fin r) (hb : 0 < q bank) (k : Nat) :
    Walk q seed (i+1+k) j (.phase bank (slot q bank k hb)) := by
  induction k with
  | zero => exact p.red (.start bank hb)
  | succ k ih =>
    have t := Walk.red ih (Red.advance bank (slot q bank k hb))
    rwa [next_slot bank k hb] at t

theorem redClock (p : Walk q seed i j .b) (k : Nat) : Walk q seed (i+1+k) j .c := by
  induction k with
  | zero => exact p.red .bc
  | succ k ih => exact ih.red .cc

theorem reachClock (p : Walk q seed i j .a) (k : Nat) :
    Walk q seed (i+1+k) (j+1+1) .s := (redClock (p.blue .ab) k).blue .cs

theorem directGuard (p : Walk q seed i j .a) :
    Walk q seed (i+1) (j+1+1) .w := ((p.blue .ab).blue .bg).red .gw

theorem bankGuard (p : Walk q seed i j .a) (bank : Fin r) (hb : 0 < q bank)
    (k : Nat) (honest : ¬ q bank ∣ k+1) :
    Walk q seed (i+1+1+k) (j+1+1) .w := by
  have f := enterPhase (p.red .az) bank hb k
  have ne : (slot q bank k hb).val+1 ≠ q bank := fun equal =>
    honest ((slot_forbidden_iff hb).mp equal)
  exact (f.blue (.exit bank (slot q bank k hb) ne)).blue .hw

def admissible (seed : Vertex q) : Prop :=
  seed ≠ .b ∧ seed ≠ .c ∧ seed ≠ .s

private theorem toB (h : admissible seed) (f : Walk q seed i j .b) :
    ∃ l, Walk q seed i l .a ∧ j=l+1 := by
  cases f with
  | init => exact (h.1 rfl).elim
  | red w e => cases e
  | blue w e =>
    cases e
    exact ⟨_,w,rfl⟩

private theorem toC (ok : admissible seed) (f : Walk q seed i j v)
    (tip : v = .c) :
    ∃ a b k, Walk q seed a b .a ∧ i=a+1+k ∧ j=b+1 := by
  induction f with
  | init => exact (ok.2.1 tip).elim
  | @red i j u v f e ih =>
    subst v
    cases e with
    | bc =>
      obtain ⟨l,w,eq⟩ := toB ok f
      exact ⟨i,l,0,w,rfl,eq⟩
    | cc =>
      obtain ⟨a,b,k,w,hr,hb⟩ := ih rfl
      exact ⟨a,b,k+1,w,by omega,hb⟩
  | blue f e ih => cases tip; cases e

theorem toS_suffix (ok : admissible seed) (f : Walk q seed i j .s) :
    ∃ a b k, Walk q seed a b .a ∧ i = a+1+k ∧ j=b+1+1 := by
  cases f with
  | init => exact (ok.2.2 rfl).elim
  | red f e => cases e
  | blue f e =>
    cases e
    obtain ⟨a,b,k,w,hr,hb⟩ := toC ok f rfl
    exact ⟨a,b,k,w,hr,by omega⟩

/-- Universal exclusion of early target singletons, including all actual
private input starting points and all final visits to the root. -/
theorem early_is_shadowed (hq : ∀ bank, 2 ≤ q bank) (P : Nat)
    (least : ∀ k, (∀ bank, q bank ∣ k) → P ∣ k)
    (ok : admissible seed) (f : Walk q seed i j .s) (early : i+j+1 < P+4) :
    Walk q seed i j .w := by
  obtain ⟨a,b,k,p,rfl,rfl⟩ := toS_suffix ok f
  cases k with
  | zero => exact directGuard p
  | succ k =>
    have bad : ¬ (∀ bank, q bank ∣ k+1) := by
      intro all
      have le := Nat.le_of_dvd (by omega : 0 < k+1) (least _ all)
      omega
    classical
    have non : ∃ bank, ¬ q bank ∣ k+1 := Classical.byContradiction fun no =>
      bad (fun bank => Classical.byContradiction fun nd => no ⟨bank,nd⟩)
    obtain ⟨bank,hn⟩ := non
    have g := bankGuard p bank (by have := hq bank; omega) k hn
    have eq : a+1+1+k=a+1+(k+1) := by omega
    simpa only [eq] using g


/-- Exact low-blue situations needed by the certificate. The lemma below
proves necessity for actual walks, including every possible repeated visit. -/
inductive Prefix (q : Fin r → Nat) : Nat → Nat → Vertex q → Prop where
  | start : Prefix q 0 0 .a
  | splitter : Prefix q 1 0 .z
  | bank (l : Fin r) (hp : 0<q l) (k : Nat) : Prefix q (1+1+k) 0 (.phase l (slot q l k hp))
  | b : Prefix q 0 1 .b
  | c (k : Nat) : Prefix q (1+k) 1 .c
  | h (l : Fin r) (k : Nat) : ¬ q l ∣ k+1 → Prefix q (1+1+k) 1 .h
  | s (k : Nat) : Prefix q (1+k) 2 .s
  | guard : Prefix q 0 2 .guard
  | byGuard : Prefix q 1 2 .w
  | byBank (l : Fin r) (k : Nat) : ¬ q l ∣ k+1 → Prefix q (1+1+k) 2 .w

theorem prefixComplete (f : Walk q .a i j v) (cap : j≤2) : Prefix q i j v := by
  induction f with
  | init => exact .start
  | red f e ih =>
    cases ih cap with
    | start => cases e; exact .splitter
    | splitter => cases e with | start l hp => exact .bank l hp 0
    | bank l hp k =>
      cases e
      rw [next_slot l k hp]
      exact .bank l hp (k+1)
    | b => cases e; exact .c 0
    | c k => cases e; exact .c (k+1)
    | h l k bad => cases e
    | s k => cases e
    | guard => cases e; exact .byGuard
    | byGuard => cases e
    | byBank l k bad => cases e
  | blue f e ih =>
    cases ih (by omega) with
    | start => cases e; exact .b
    | splitter => cases e
    | bank l hp k =>
      cases e with | exit l t hn =>
        exact .h l k (fun div => hn ((slot_forbidden_iff hp).mpr div))
    | b => cases e; exact .guard
    | c k => cases e; exact .s k
    | h l k bad => cases e; exact .byBank l k bad
    | s k => omega
    | guard => omega
    | byGuard => omega
    | byBank l k bad => omega

private theorem caseA (f : Prefix q i j v) (h : i=0 ∧ j=0) : v=.a := by
  cases f <;> first | rfl | omega

private theorem caseB (f : Prefix q i j v) (h : i=0 ∧ j=1) : v=.b := by
  cases f <;> first | rfl | omega

private theorem caseC (f : Prefix q i j v) (h : i=1 ∧ j=1) : v=.c := by
  cases f <;> first | rfl | omega

theorem seedAOnly (f : Walk q .a 0 0 v) : v=.a :=
  caseA (prefixComplete f (by omega)) ⟨rfl,rfl⟩

theorem earlyBOnly (f : Walk q .a 0 1 v) : v=.b :=
  caseB (prefixComplete f (by omega)) ⟨rfl,rfl⟩

theorem earlyCOnly (f : Walk q .a 1 1 v) : v=.c :=
  caseC (prefixComplete f (by omega)) ⟨rfl,rfl⟩

/-- Global at the early main channel slice: every actual path has been checked,
not only the designated target branch. The excluded endpoint is the real gate w. -/
theorem releaseOnly (P : Nat) (positive : 0<P) (all : ∀ bank, q bank ∣ P)
    (f : Walk q .a i j v) (hr : i=P+1) (hb : j=2) : v=.s := by
  have cert := prefixComplete f (by omega)
  cases cert with
  | start => omega
  | splitter => omega
  | bank l hp k => omega
  | b => omega
  | c k => omega
  | h l k bad => omega
  | s k => rfl
  | guard => omega
  | byGuard => omega
  | byBank l k bad =>
    have eq : k+1=P := by omega
    exact (bad (eq ▸ all l)).elim

def periodOn (q : Fin r → Nat) (L : List (Fin r)) : Nat :=
  L.foldr (fun i a => Nat.lcm (q i) a) 1

def period (q : Fin r → Nat) : Nat := periodOn q (List.finRange r)

theorem dvd_periodOn (L : List (Fin r)) {i : Fin r} (hi : i∈L) : q i ∣ periodOn q L := by
  induction L with
  | nil => simp at hi
  | cons l L ih =>
    change q i ∣ Nat.lcm (q l) (periodOn q L)
    rcases List.mem_cons.mp hi with h|h
    · subst l
      exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

theorem least_periodOn (L : List (Fin r)) (k : Nat)
    (all : ∀ i∈L, q i ∣ k) : periodOn q L ∣ k := by
  induction L with
  | nil => simp [periodOn]
  | cons l L ih =>
    change Nat.lcm (q l) (periodOn q L) ∣ k
    exact Nat.lcm_dvd (all l List.mem_cons_self) (ih (fun i e => all i (List.mem_cons_of_mem _ e)))

theorem pos_periodOn (L : List (Fin r)) (pos : ∀ i, 0<q i) : 0<periodOn q L := by
  induction L with
  | nil => change 0<1; decide
  | cons l L ih =>
    change 0<Nat.lcm (q l) (periodOn q L)
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := pos l; omega) (by omega))

theorem releaseAndBarrier (hq : ∀ l, 2≤q l) :
    Walk q .a (period q+1) 2 .s ∧
      (∀ v, Walk q .a (period q+1) 2 v → v=.s) ∧
      (∀ seed, admissible seed → ∀ i j, i+j+1<period q+4 →
        Walk q seed i j .s → Walk q seed i j .w) := by
  have positive := pos_periodOn (q:=q) (List.finRange r) (fun i => by have := hq i; omega)
  change 0<period q at positive
  have all (bank) : q bank ∣ period q := dvd_periodOn _ (by simp [List.finRange])
  have least : ∀ k, (∀ bank, q bank ∣ k) → period q ∣ k :=
    fun k hk => least_periodOn _ k (fun bank _ => hk bank)
  refine ⟨?_,fun v f => releaseOnly _ positive all f rfl rfl,?_⟩
  · have f := reachClock (Walk.init : Walk q .a 0 0 .a) (period q)
    simpa only [Nat.zero_add, Nat.add_comm 1] using f
  · intro seed h i j early f
    exact early_is_shadowed hq (period q) least h f early


theorem Walk.join {r' b' : Nat} (p : Walk q seed i j u) (s : Walk q u r' b' v) :
    Walk q seed (i+r') (j+b') v := by
  induction s with
  | init => simpa only [Nat.add_zero] using p
  | red s e ih => rw [← Nat.add_assoc]; exact ih.red e
  | blue s e ih => rw [← Nat.add_assoc]; exact ih.blue e

theorem fromA (hq : ∀ l, 2≤q l) (hr : 0<r) (v : Vertex q) :
    ∃ i j, Walk q .a i j v := by
  cases v with
  | a => exact ⟨0,0,.init⟩
  | b => exact ⟨0,1,Walk.init.blue .ab⟩
  | c => exact ⟨1,1,(Walk.init.blue .ab).red .bc⟩
  | s => exact ⟨1,2,reachClock Walk.init 0⟩
  | z => exact ⟨1,0,Walk.init.red .az⟩
  | guard => exact ⟨0,2,(Walk.init.blue .ab).blue .bg⟩
  | h =>
    let l : Fin r := ⟨0,hr⟩
    have hp : 0<q l := by have := hq l; omega
    have j0 : (slot q l 0 hp).val+1 ≠ q l := by
      have hs := hq l
      simp [slot]
      omega
    exact ⟨2,1,(enterPhase (Walk.init.red .az) l hp 0).blue (.exit l _ j0)⟩
  | w => exact ⟨1,2,directGuard Walk.init⟩
  | phase l t =>
    have hp : 0<q l := by have := t.isLt; omega
    have matchT : slot q l t.val hp = t := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt t.isLt
    have f := enterPhase ((Walk.init : Walk q .a 0 0 .a).red .az) l hp t.val
    rw [matchT] at f
    exact ⟨2+t.val,0,f⟩

theorem toA (hq : ∀ l, 2≤q l) (hr : 0<r) (v : Vertex q) :
    ∃ i j, Walk q v i j .a := by
  cases v with
  | a => exact ⟨0,0,.init⟩
  | b => exact ⟨1,2,((Walk.init.blue .bg).red .gw).blue .wa⟩
  | c => exact ⟨0,2,(Walk.init.blue .cs).blue .sa⟩
  | s => exact ⟨0,1,Walk.init.blue .sa⟩
  | guard => exact ⟨1,1,(Walk.init.red .gw).blue .wa⟩
  | h => exact ⟨0,2,(Walk.init.blue .hw).blue .wa⟩
  | w => exact ⟨0,1,Walk.init.blue .wa⟩
  | phase l t =>
    by_cases neq : t.val+1 ≠ q l
    · exact ⟨0,3,(((Walk.init.blue (.exit l t neq)).blue .hw).blue .wa)⟩
    · have hz : (next t).val = 0 := by simp only [next,show t.val+1=q l by omega,Nat.mod_self]
      have neq0 : (next t).val+1 ≠ q l := by have := hq l; omega
      exact ⟨1,3,((((Walk.init.red (.advance l t)).blue (.exit l _ neq0)).blue .hw).blue .wa)⟩
  | z =>
    let l : Fin r := ⟨0,hr⟩
    have hp : 0<q l := by have := hq l; omega
    have j0 : (slot q l 0 hp).val+1 ≠ q l := by
      have hs := hq l
      simp [slot]
      omega
    exact ⟨1,3,(((enterPhase Walk.init l hp 0).blue (.exit l _ j0)).blue .hw).blue .wa⟩

theorem strongAbstract (hq : ∀ l, 2≤q l) (hr : 0<r) (u v : Vertex q) :
    ∃ i j, Walk q u i j v := by
  obtain ⟨i,j,f⟩ := toA hq hr u
  obtain ⟨a,b,g⟩ := fromA hq hr v
  exact ⟨i+a,j+b,f.join g⟩

end ILR.G1Clock

#print axioms ILR.G1Clock.early_is_shadowed

#print axioms ILR.G1Clock.releaseAndBarrier

#print axioms ILR.G1Clock.strongAbstract
