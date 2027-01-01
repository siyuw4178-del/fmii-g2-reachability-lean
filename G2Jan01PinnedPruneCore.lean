
import G2Jan01PinnedPrimeAssembly
import G2Jan01PinnedOffsets

namespace ILR.G2Pinned.Design

/-! Retain any chosen subset of the original physical bouquets. The global
spines, clock, mask and feeder keep their original vertices and depths;
the index is merely an injective relabeling of kept bouquets. -/
structure Selection (J : Design) where
  size : Nat
  old : Fin size → Fin J.q
  injective : Function.Injective old

namespace Selection
variable {J : Design} (K : Selection J)
def design : Design where
  q := K.size
  a i := J.a (K.old i)
  r i := J.r (K.old i)
  b i := J.b (K.old i)
  A := J.A
  T := J.T
  m := J.m
  hA := J.hA
  hAm := J.hAm
  hm := J.hm
  ha i := J.ha (K.old i)
  hr i := J.hr (K.old i)
  hb i := J.hb (K.old i)
  hua i := J.hua (K.old i)
  hvb i := J.hvb (K.old i)
  gate x i e := J.gate x (K.old i) e

def embed : K.design.Payload → J.Payload
  | .c0 => .c0
  | .c1 => .c1
  | .target => .target
  | .feed i => .feed i
  | .mask i => .mask i
  | .flower i e => .flower (K.old i) e

theorem embed_injective : Function.Injective K.embed := by
  intro v w h
  cases v <;> cases w <;> simp only [embed] at h <;> try cases h <;> try rfl
  case flower.flower i e j f =>
    obtain ⟨he,hf⟩ := Design.Payload.flower.inj h
    have same := K.injective he
    subst j
    cases hf
    rfl

def retained : J.Payload → Prop
  | .flower i _ => ∃ j, K.old j=i
  | _ => True

theorem retained_embed (w : K.design.Payload) : K.retained (K.embed w) := by
  cases w <;> simp [retained,embed]

theorem exists_inverse {w : J.Payload} (h : K.retained w) :
    ∃ z : K.design.Payload, K.embed z=w := by
  cases w with
  | c0 => exact ⟨.c0,rfl⟩
  | c1 => exact ⟨.c1,rfl⟩
  | target => exact ⟨.target,rfl⟩
  | feed i => exact ⟨.feed i,rfl⟩
  | mask i => exact ⟨.mask i,rfl⟩
  | flower i e =>
    obtain ⟨q,hq⟩ := h
    subst i
    exact ⟨.flower q e,rfl⟩

noncomputable def inverse (w : J.Payload) (h : K.retained w) : K.design.Payload :=
  Classical.choose (K.exists_inverse h)
theorem inverse_spec (w : J.Payload) (h : K.retained w) : K.embed (K.inverse w h)=w :=
  Classical.choose_spec (K.exists_inverse h)

theorem embed_R_forward {v w : K.design.Payload} (h : K.design.R v w) :
    J.R (K.embed v) (K.embed w) := by
  cases h with
  | clock => exact .clock
  | feed e => exact .feed e
  | mask e c => exact .mask e c
  | flower e => exact .flower e

theorem embed_B_forward {v w : K.design.Payload} (h : K.design.B v w) :
    J.B (K.embed v) (K.embed w) := by
  cases h with
  | lap => exact .lap
  | finish => exact .finish
  | load g => exact .load g
  | mask e c => exact .mask e c
  | flower e => exact .flower e

theorem flower_R_connection {i j : Fin J.q} {u : J.Flower i} {v : J.Flower j}
    (h : J.R (.flower i u) (.flower j v)) :
    ∃ e : i=j, BNode.red (e ▸ u) v := by
  cases h with | flower he => exact ⟨rfl,he⟩

theorem flower_B_connection {i j : Fin J.q} {u : J.Flower i} {v : J.Flower j}
    (h : J.B (.flower i u) (.flower j v)) :
    ∃ e : i=j, BNode.blue (e ▸ u) v := by
  cases h with | flower he => exact ⟨rfl,he⟩

theorem embed_R_backward {v w : K.design.Payload} (h : J.R (K.embed v) (K.embed w)) :
    K.design.R v w := by
  cases v <;> cases w <;> simp only [embed] at h
  all_goals
    first
    | (cases h <;> first | exact Design.R.clock | exact Design.R.feed ‹_› |
          exact Design.R.mask ‹_› ‹_›)
    | (rename_i i e j f
       obtain ⟨he,hh⟩ := flower_R_connection h
       have same := K.injective he
       subst j
       exact .flower hh)

theorem embed_B_backward {v w : K.design.Payload} (h : J.B (K.embed v) (K.embed w)) :
    K.design.B v w := by
  cases v <;> cases w <;> simp only [embed] at h
  all_goals
    first
    | (cases h <;> first | exact Design.B.lap | exact Design.B.finish |
          exact Design.B.load ‹_› | exact Design.B.mask ‹_› ‹_›)
    | (rename_i i e j f
       obtain ⟨he,hh⟩ := flower_B_connection h
       have same := K.injective he
       subst j
       exact .flower hh)

/-- The induced physical payload is the original adjacency restricted to
the retained states; no new edges or extra input channel. -/
theorem red_induced (v w : K.design.Payload) :
    K.design.R v w ↔ J.R (K.embed v) (K.embed w) :=
  ⟨K.embed_R_forward,K.embed_R_backward⟩
theorem blue_induced (v w : K.design.Payload) :
    K.design.B v w ↔ J.B (K.embed v) (K.embed w) :=
  ⟨K.embed_B_forward,K.embed_B_backward⟩

theorem retained_private_path {s w : J.Payload} {x y : Nat}
    (head : Routing.PrivateHead s) (kept : K.retained s)
    (p : Path J.R J.B s x y w) : K.retained w := by
  cases s <;> try contradiction
  case mask i =>
    have hh := J.mask_paths p
    cases w <;> try contradiction
    exact trivial
  case flower i e =>
    have hh := J.flower_paths p
    cases w <;> try contradiction
    case flower j f =>
      obtain ⟨eq,_⟩ := hh
      subst j
      exact kept

noncomputable def redRun (C : Run J.R J.B)
    (hh : Routing.PrivateHead C.head) (hk : K.retained C.head) :
    Run K.design.R K.design.B where
  len := C.len
  pos := C.pos
  item i := K.inverse (C.item i) (K.retained_private_path hh hk (C.reaches i.val i.isLt))
  noSwitch i v h := by
    have ho := K.embed_B_forward h
    rw [K.inverse_spec] at ho
    exact C.noSwitch i (K.embed v) ho
  next i hi v := by
    constructor
    · intro h
      have ho := K.embed_R_forward h
      rw [K.inverse_spec] at ho
      apply K.embed_injective
      rw [K.inverse_spec]
      exact (C.next i hi _).1 ho
    · rintro rfl
      apply K.embed_R_backward
      rw [K.inverse_spec,K.inverse_spec]
      exact (C.next i hi _).2 rfl

noncomputable def blueRun (C : Run J.B J.R)
    (hh : Routing.PrivateHead C.head) (hk : K.retained C.head) :
    Run K.design.B K.design.R where
  len := C.len
  pos := C.pos
  item i := K.inverse (C.item i) (K.retained_private_path hh hk (C.reaches i.val i.isLt).flip)
  noSwitch i v h := by
    have ho := K.embed_R_forward h
    rw [K.inverse_spec] at ho
    exact C.noSwitch i (K.embed v) ho
  next i hi v := by
    constructor
    · intro h
      have ho := K.embed_B_forward h
      rw [K.inverse_spec] at ho
      apply K.embed_injective
      rw [K.inverse_spec]
      exact (C.next i hi _).1 ho
    · rintro rfl
      apply K.embed_B_backward
      rw [K.inverse_spec,K.inverse_spec]
      exact (C.next i hi _).2 rfl

theorem redRun_embed (C : Run J.R J.B) (hh : Routing.PrivateHead C.head)
    (hk : K.retained C.head) (i : Fin C.len) :
    K.embed ((K.redRun C hh hk).item i)=C.item i := K.inverse_spec _ (K.retained_private_path hh hk (C.reaches i.val i.isLt))
theorem blueRun_embed (C : Run J.B J.R) (hh : Routing.PrivateHead C.head)
    (hk : K.retained C.head) (i : Fin C.len) :
    K.embed ((K.blueRun C hh hk).item i)=C.item i := K.inverse_spec _ (K.retained_private_path hh hk (C.reaches i.val i.isLt).flip)

theorem private_head_iff (s : K.design.Payload) :
    Routing.PrivateHead s ↔ Routing.PrivateHead (K.embed s) := by cases s <;> exact Iff.rfl

/-- If a run contains a surviving vertex, its original head also survives.
This proves that filtering runs cannot drop a required witness. -/
theorem retained_start_from_end {s w : J.Payload} {x y : Nat}
    (hh : Routing.PrivateHead s) (p : Path J.R J.B s x y w)
    (hk : K.retained w) : K.retained s := by
  cases s <;> try contradiction
  case mask => exact trivial
  case flower i e =>
    have hh := J.flower_paths p
    cases w <;> try contradiction
    case flower j f =>
      obtain ⟨he,_⟩ := hh
      subst j
      exact hk

end Selection
end ILR.G2Pinned.Design

#print axioms ILR.G2Pinned.Design.Selection.red_induced
#print axioms ILR.G2Pinned.Design.Selection.blue_induced
#print axioms ILR.G2Pinned.Design.Selection.redRun_embed
#print axioms ILR.G2Pinned.Design.Selection.blueRun_embed
#print axioms ILR.G2Pinned.Design.Selection.retained_start_from_end

