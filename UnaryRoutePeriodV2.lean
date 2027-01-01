import LabelTrace

/-! A finite unary walk can be shortened at one actual visited cyclic SCC.
The two modular representatives retain the anchor at the join. Thus periods
compose across arbitrarily many SCCs without combining their lengths
arithmetically or turning one walk into a different graph. -/
namespace ILR.UPV2

open ILR.LabelTrace

variable {α : Type} {E : α → α → Prop}

inductive Walk (E : α → α → Prop) (s : α) : Nat → α → Prop where
  | init : Walk E s 0 s
  | step {k u v} : Walk E s k u → E u v → Walk E s (k+1) v

namespace Walk
variable {s v u : α} {i j : Nat}

theorem join (a : Walk E s i u) (b : Walk E u j v) : Walk E s (i+j) v := by
  induction b with
  | init => simpa only [Nat.add_zero] using a
  | step f e ih => rw [←Nat.add_assoc]; exact .step ih e

theorem repetitions (w : Walk E s i s) (k : Nat) : Walk E s (k*i) s := by
  induction k with
  | zero => simpa only [Nat.zero_mul] using (.init : Walk E s 0 s)
  | succ k ih => rw [Nat.succ_mul]; exact ih.join w
end Walk

def EmptyEdge (_ _ : α) : Prop := False

theorem traceOf {s v : α} {i : Nat} (w : Walk E s i v) :
    ∃ L, Trace E EmptyEdge s i 0 v L := by
  induction w with
  | init => exact ⟨_, .start⟩
  | step w e ih =>
    obtain ⟨L,f⟩ := ih
    exact ⟨_,.red f e⟩

theorem walkOfTrace {s v : α} {i j : Nat} {L : List α} (f : Trace E EmptyEdge s i j v L) :
    Walk E s i v := by
  induction f with
  | start => exact .init
  | red w e ih => exact .step ih e
  | blue w e ih => exact e.elim

theorem splitTrace {s x v : α} {i j : Nat} {L : List α}
    (f : Trace E EmptyEdge s i j v L) (hx : x∈L) :
    ∃ a b, a+b=i ∧ Walk E s a x ∧ Walk E x b v := by
  induction f with
  | start =>
    have eq := List.mem_singleton.mp hx
    subst x
    exact ⟨0,0,rfl,.init,.init⟩
  | @red i j u v L f e ih =>
    rcases List.mem_cons.mp hx with same|atL
    · subst x
      exact ⟨i+1,0,rfl, .step (walkOfTrace f) e,.init⟩
    · obtain ⟨a,b,eq,p,g⟩ := ih atL
      exact ⟨a,b+1,by omega,p,.step g e⟩
  | blue f e ih => exact e.elim

theorem vertexLengthLe [DecidableEq α] {L K : List α}
    (nd : L.Nodup) (sub : L ⊆ K) : L.length≤K.length := by
  induction L generalizing K with
  | nil => simp
  | cons x L ih =>
    obtain ⟨out,nod⟩ := List.nodup_cons.mp nd
    have hx := sub List.mem_cons_self
    have hs : L ⊆ K.erase x := by
      intro y hy
      have ne : y≠x := by intro eq; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    have le := ih nod hs
    rw [List.length_erase_of_mem hx] at le
    simp only [List.length_cons]
    have := List.length_pos_of_mem hx
    omega

def HasCycle (E : α → α → Prop) (s : α) : Prop :=
  ∃ k, 0<k ∧ Walk E s k s

theorem splitRepeated {s v : α} {i j : Nat} {L : List α}
    (f : Trace E EmptyEdge s i j v L) (rep : ¬ L.Nodup) :
    ∃ x a b, a+b=i ∧ Walk E s a x ∧ Walk E x b v ∧ HasCycle E x := by
  induction f with
  | start => exact (rep (by simp)).elim
  | @red i j u v L f e ih =>
    by_cases atL : v∈L
    · obtain ⟨a,b,sum,pre,post⟩ := splitTrace f atL
      exact ⟨v,a,b+1,by omega,pre,.step post e,⟨b+1,by omega,.step post e⟩⟩
    · have after : ¬L.Nodup := fun no => rep (List.nodup_cons.mpr ⟨atL,no⟩)
      obtain ⟨x,a,b,sum,pre,post,cyc⟩ := ih after
      exact ⟨x,a,b+1,by omega,pre,.step post e,cyc⟩
  | blue f e ih => exact e.elim

theorem longHitsCycle [DecidableEq α] {s v : α} {i : Nat}
    (L : List α) (full : ∀ x, x∈L) (w : Walk E s i v) (long : L.length≤i) :
    ∃ x a b, a+b=i ∧ Walk E s a x ∧ Walk E x b v ∧ HasCycle E x := by
  obtain ⟨V,f⟩ := traceOf w
  apply splitRepeated f
  intro nd
  have hl := vertexLengthLe nd (fun x _ => full x)
  rw [f.length] at hl
  omega

private def modVertex (p : Nat) (hp : 0<p) (v : α) (i : Nat) : α × Fin p :=
  (v,⟨i%p,Nat.mod_lt _ hp⟩)

private def modEdge (E : α → α → Prop) {p : Nat} (a b : α × Fin p) : Prop :=
  E a.1 b.1 ∧ b.2.val=(a.2.val+1)%p

private def modEnum (L : List α) (p : Nat) : List (α × Fin p) :=
  L.flatMap (fun a => (List.finRange p).map (fun b => (a,b)))

private theorem modEnumFull {L : List α} (full : ∀ x, x∈L) {p : Nat}
    (z : α × Fin p) : z∈modEnum L p := by
  exact List.mem_flatMap.mpr ⟨z.1,full _,
    List.mem_map.mpr ⟨z.2,by simp [List.finRange],rfl⟩⟩

private theorem modEnumLength (L : List α) (p : Nat) : (modEnum L p).length=L.length*p := by
  induction L with
  | nil => simp [modEnum]
  | cons x L ih =>
    simp [modEnum] at ih ⊢
    rw [ih,Nat.succ_mul,Nat.add_comm]

private theorem modEncode {s v : α} {p i : Nat} (hp : 0<p) (w : Walk E s i v) :
    ∃ L, Trace (modEdge E) EmptyEdge (modVertex p hp s 0) i 0 (modVertex p hp v i) L := by
  induction w with
  | init => exact ⟨_,.start⟩
  | @step i u v f e ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨_,.red h ⟨e,?_⟩⟩
    change (i+1)%p=(i%p+1)%p
    rw [Nat.mod_add_mod]

private theorem modDecode {s : α} {p i j : Nat} (hp : 0<p) {a : α × Fin p}
    {L : List (α × Fin p)} (f : Trace (modEdge E) EmptyEdge (modVertex p hp s 0) i j a L) :
    Walk E s i a.1 ∧ a.2.val=i%p := by
  induction f with
  | start => exact ⟨.init,rfl⟩
  | red w e ih =>
    exact ⟨.step ih.1 e.1, by rw [e.2,ih.2,Nat.mod_add_mod]⟩
  | blue w e ih => exact e.elim

theorem shortModulo [DecidableEq α] {s v : α} {p i : Nat}
    (L : List α) (full : ∀ x, x∈L) (hp : 0<p) (w : Walk E s i v) :
    ∃ a, a≤i ∧ a+1≤L.length*p ∧ a%p=i%p ∧ Walk E s a v := by
  obtain ⟨T,f⟩ := modEncode hp w
  obtain ⟨a,b,_,g,le,zero,len⟩ := f.bounded (modEnum L p) (modEnumFull full)
  have bl : b=0 := by omega
  subst b
  have ⟨walk,eq⟩ := modDecode hp g
  rw [modEnumLength,Nat.add_zero] at len
  exact ⟨a,le,len,eq.symm,walk⟩

def PeriodCover (E : α → α → Prop) (P B : Nat) : Prop :=
  ∀ x, HasCycle E x → ∃ c p a b, 0<p ∧ p≤B ∧ p∣P ∧
    Walk E x a c ∧ Walk E c b x ∧ Walk E c p c

theorem enlargeSameResidue {a b p : Nat} (le : a≤b) (eq : a%p=b%p) :
    ∃ k, b=a+p*k := by
  have x := Nat.mod_add_div a p
  have y := Nat.mod_add_div b p
  refine ⟨b/p-a/p,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem cycleDetour {x c : α} {a b p : Nat} (pp : 0<p)
    (f : Walk E x a c) (g : Walk E c b x) :
    ∃ d, (d+b)%p=0 ∧ Walk E x d c := by
  let d := (p-1)*(a+b)+a
  have hp : (p-1).succ=p := by omega
  have pay : d+b=p*(a+b) := by
    dsimp [d]
    rw [Nat.succ_eq_add_one] at hp
    calc
      (p-1)*(a+b)+a+b=(p-1)*(a+b)+(a+b) := by omega
      _ = ((p-1)+1)*(a+b) := by rw [Nat.add_mul,Nat.one_mul]
      _ = p*(a+b) := by rw [hp]
  exact ⟨d,by rw [pay,Nat.mul_mod_right],((f.join g).repetitions (p-1)).join f⟩

/-- A single visited cycle anchor suffices. It is not necessary to replace
each SCC segment or to give all cycles free entrance at the endpoints. -/
theorem rerouteLong [DecidableEq α] {s v : α} {i j P B : Nat}
    (L : List α) (full : ∀ x, x∈L) (cover : PeriodCover E P B)
    (old : Walk E s i v) (oldLong : L.length≤i)
    (enough : 2*(L.length*B)≤j) (same : i%P=j%P) :
    Walk E s j v := by
  obtain ⟨x,a,b,sum,pre,post,cyc⟩ := longHitsCycle L full old oldLong
  obtain ⟨c,p,d,e,hp,cap,div,to,back,loop⟩ := cover x cyc
  obtain ⟨f,mod0,into⟩ := cycleDetour hp to back
  obtain ⟨u,_,smallU,modU,cutU⟩ := shortModulo L full hp (pre.join into)
  obtain ⟨w,_,smallW,modW,cutW⟩ := shortModulo L full hp (back.join post)
  -- The preceding sum is split in two at the real anchor.
  have suffix : (u+w)%p=i%p := by
    calc
      (u+w)%p = ((a+f)+(e+b))%p := by
        rw [Nat.add_mod u w p,Nat.add_mod (a+f) (e+b) p,modU,modW]
      _ = (i+(f+e))%p := by rw [show a+f+(e+b)=i+(f+e) by omega]
      _ = i%p := by rw [Nat.add_mod,mod0,Nat.add_zero,Nat.mod_mod]
  have congr : j%p=i%p := by
    rw [←Nat.mod_mod_of_dvd j div,←Nat.mod_mod_of_dvd i div,same]
  have size := Nat.mul_le_mul_left L.length cap
  obtain ⟨k,paid⟩ := enlargeSameResidue (by omega : u+w≤j) (suffix.trans congr.symm)
  have real := (cutU.join (loop.repetitions k)).join cutW
  rw [paid,show u+w+p*k=u+k*p+w by rw [Nat.mul_comm p k]; omega]
  exact real

def bound (N B : Nat) : Nat := N+2*(N*B)

theorem eventualPeriodic [DecidableEq α] {s v : α} {i j P B : Nat}
    (L : List α) (full : ∀ x, x∈L) (cover : PeriodCover E P B)
    (longI : bound L.length B≤i) (longJ : bound L.length B≤j)
    (same : i%P=j%P) :
    Walk E s i v ↔ Walk E s j v := by
  unfold bound at longI longJ
  exact ⟨fun h => rerouteLong L full cover h (by omega) (by omega) same,
    fun h => rerouteLong L full cover h (by omega) (by omega) same.symm⟩

end ILR.UPV2

#print axioms ILR.UPV2.longHitsCycle
#print axioms ILR.UPV2.shortModulo
#print axioms ILR.UPV2.rerouteLong
#print axioms ILR.UPV2.eventualPeriodic
