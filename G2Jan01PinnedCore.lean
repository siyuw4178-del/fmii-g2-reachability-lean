
import ILR.GraphLemmas

/-! The W1 two-spine routing lemma, with genuine colored walks and their exact
positive FM-II support.  Spine heights are the physical depths (index + 1). -/
namespace ILR.G2Pinned

universe u v
variable {P : Type u}

inductive Path (R B : P → P → Prop) (s : P) : Nat → Nat → P → Prop where
  | nil : Path R B s 0 0 s
  | red {x y : Nat} {u v : P} : Path R B s x y u → R u v → Path R B s (x+1) y v
  | blue {x y : Nat} {u v : P} : Path R B s x y u → B u v → Path R B s x (y+1) v

theorem Path.join {R B : P → P → Prop} {a b c : P} {x y j k : Nat}
    (l : Path R B a x y b) (r : Path R B b j k c) : Path R B a (x+j) (y+k) c := by
  induction r with
  | nil => exact l
  | red _ h ih => exact ih.red h
  | blue _ h ih => exact ih.blue h

theorem Path.flip {R B : P → P → Prop} {s v : P} {x y : Nat}
    (h : Path R B s x y v) : Path B R s y x v := by
  induction h with
  | nil => exact .nil
  | red _ h ih => exact ih.blue h
  | blue _ h ih => exact ih.red h

theorem Path.map {Q : Type v} {R B : P → P → Prop} {r b : Q → Q → Prop}
    (f : P → Q) (hr : ∀ u v, R u v → r (f u) (f v)) (hb : ∀ u v, B u v → b (f u) (f v))
    {s v : P} {x y : Nat} (h : Path R B s x y v) : Path r b (f s) x y (f v) := by
  induction h with
  | nil => exact .nil
  | red _ h ih => exact ih.red (hr _ _ h)
  | blue _ h ih => exact ih.blue (hb _ _ h)

structure Run (R B : P → P → Prop) where
  len : Nat
  pos : 0 < len
  item : Fin len → P
  noSwitch : ∀ i v, ¬ B (item i) v
  next : ∀ (i : Fin len) (hi : i.val+1 < len) v,
    R (item i) v ↔ v = item ⟨i.val+1,hi⟩

def Run.head {R B : P → P → Prop} (J : Run R B) : P := J.item ⟨0,J.pos⟩

/-- With fewer same-color steps than the run length, no opposite-colored edge
can occur, even if more opposite-color steps are available in the grid cell. -/
theorem Run.rigidity {R B : P → P → Prop} (J : Run R B)
    {x y : Nat} {v : P} (p : Path R B J.head x y v) (hx : x < J.len) :
    y = 0 ∧ v = J.item ⟨x,hx⟩ := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | @red x y u v _ he ih =>
    obtain ⟨hy,hu⟩ := ih (by omega)
    subst u
    exact ⟨hy, (J.next _ hx _).mp he⟩
  | @blue x y u v _ he ih =>
    obtain ⟨_,hu⟩ := ih hx
    subst u
    exact False.elim (J.noSwitch _ _ he)

/-- The prescribed point of a run is reached by a physical monochromatic walk. -/
theorem Run.reaches {R B : P → P → Prop} (J : Run R B)
    (x : Nat) (hx : x < J.len) : Path R B J.head x 0 (J.item ⟨x,hx⟩) := by
  induction x with
  | zero => exact .nil
  | succ x ih => exact (ih (by omega)).red ((J.next _ hx _).mpr rfl)

theorem Run.singleton_iff {R B : P → P → Prop} (J : Run R B)
    {x y : Nat} {v : P} (hx : x < J.len) :
    Path R B J.head x y v ↔ y = 0 ∧ v = J.item ⟨x,hx⟩ := by
  constructor
  · exact fun h => J.rigidity h hx
  · rintro ⟨rfl,rfl⟩
    exact J.reaches x hx

inductive Vertex (nr nb : Nat) (P : Type u) where
  | root
  | redSpine (i : Fin nr)
  | blueSpine (i : Fin nb)
  | core (v : P)

structure Layout (nr nb : Nat) (P : Type u) where
  r : P → P → Prop
  b : P → P → Prop
  redPort : Fin nb → P → Prop
  bluePort : Fin nr → P → Prop

namespace Layout
variable {nr nb : Nat} (L : Layout nr nb P)

inductive Red : Vertex nr nb P → Vertex nr nb P → Prop where
  | begin {i : Fin nr} : i.val = 0 → Red .root (.redSpine i)
  | along {i j : Fin nr} : j.val = i.val+1 → Red (.redSpine i) (.redSpine j)
  | exit {i : Fin nb} {v : P} : L.redPort i v → Red (.blueSpine i) (.core v)
  | stay {v w : P} : L.r v w → Red (.core v) (.core w)

inductive Blue : Vertex nr nb P → Vertex nr nb P → Prop where
  | begin {i : Fin nb} : i.val = 0 → Blue .root (.blueSpine i)
  | along {i j : Fin nb} : j.val = i.val+1 → Blue (.blueSpine i) (.blueSpine j)
  | exit {i : Fin nr} {v : P} : L.bluePort i v → Blue (.redSpine i) (.core v)
  | stay {v w : P} : L.b v w → Blue (.core v) (.core w)

/-- Every physical path either stays on its pure axis or exits one spine
exactly once and follows a real internal path. -/
inductive Normal : Nat → Nat → Vertex nr nb P → Prop where
  | atRoot : Normal 0 0 .root
  | redAxis (i : Fin nr) : Normal (i.val+1) 0 (.redSpine i)
  | blueAxis (i : Fin nb) : Normal 0 (i.val+1) (.blueSpine i)
  | exitRed (i : Fin nb) {v w : P} {x y : Nat} :
      L.redPort i v → Path L.r L.b v x y w → Normal (x+1) (i.val+1+y) (.core w)
  | exitBlue (i : Fin nr) {v w : P} {x y : Nat} :
      L.bluePort i v → Path L.r L.b v x y w → Normal (i.val+1+x) (y+1) (.core w)

theorem normal_of_path {s : Vertex nr nb P} {x y : Nat}
    (h : Path L.Red L.Blue .root x y s) : L.Normal x y s := by
  induction h with
  | nil => exact .atRoot
  | @red x y u v _ he ih =>
    cases he with
    | @begin i hi =>
      cases ih
      simpa only [hi] using Normal.redAxis (L := L) i
    | @along i j eq =>
      cases ih
      simpa only [eq] using Normal.redAxis (L := L) j
    | @exit i v port =>
      cases ih
      simpa using Normal.exitRed (L := L) i port (.nil : Path L.r L.b v 0 0 v)
    | stay he =>
      cases ih with
      | exitRed i port p => exact Normal.exitRed (L := L) i port (p.red he)
      | exitBlue i port p => exact Normal.exitBlue (L := L) i port (p.red he)
  | @blue x y u v _ he ih =>
    cases he with
    | @begin i hi =>
      cases ih
      simpa only [hi] using Normal.blueAxis (L := L) i
    | @along i j eq =>
      cases ih
      simpa only [eq] using Normal.blueAxis (L := L) j
    | @exit i v port =>
      cases ih
      simpa using Normal.exitBlue (L := L) i port (.nil : Path L.r L.b v 0 0 v)
    | stay he =>
      cases ih with
      | exitRed i port p => exact Normal.exitRed (L := L) i port (p.blue he)
      | exitBlue i port p => exact Normal.exitBlue (L := L) i port (p.blue he)

theorem axis_red (i : Fin nr) : Path L.Red L.Blue .root (i.val+1) 0 (.redSpine i) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => exact Path.nil.red (.begin rfl)
  | succ i ih =>
    exact (ih (by omega)).red (.along rfl)

theorem axis_blue (i : Fin nb) : Path L.Red L.Blue .root 0 (i.val+1) (.blueSpine i) := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => exact Path.nil.blue (.begin rfl)
  | succ i ih =>
    exact (ih (by omega)).blue (.along rfl)

theorem path_of_normal {s : Vertex nr nb P} {x y : Nat}
    (h : L.Normal x y s) : Path L.Red L.Blue .root x y s := by
  cases h with
  | atRoot => exact .nil
  | redAxis i => exact L.axis_red i
  | blueAxis i => exact L.axis_blue i
  | exitRed i port p =>
    have pref := (L.axis_blue i).red (.exit port)
    have suf := p.map (Vertex.core : P → Vertex nr nb P) (R := L.r) (B := L.b)
      (r := L.Red) (b := L.Blue) (fun _ _ h => .stay h) (fun _ _ h => .stay h)
    simpa only [Nat.add_comm 1] using pref.join suf
  | exitBlue i port p =>
    have pref := (L.axis_red i).blue (.exit port)
    have suf := p.map (Vertex.core : P → Vertex nr nb P) (R := L.r) (B := L.b)
      (r := L.Red) (b := L.Blue) (fun _ _ h => .stay h) (fun _ _ h => .stay h)
    simpa only [Nat.add_comm 1] using pref.join suf

theorem path_iff_normal {s : Vertex nr nb P} {x y : Nat} :
    Path L.Red L.Blue .root x y s ↔ L.Normal x y s :=
  ⟨L.normal_of_path, L.path_of_normal⟩

theorem isotropic_root {v : Vertex nr nb P} (h : Path L.Red L.Blue .root 0 0 v) :
    v = .root := by cases h; rfl

theorem red_axis_outcome {x y : Nat} {v : Vertex nr nb P} (h : L.Normal x y v)
    (hy : y = 0) (i : Fin nr) (hx : x = i.val+1) : v = .redSpine i := by
  cases h with
  | atRoot => omega
  | redAxis j => congr; exact Fin.ext (by omega)
  | blueAxis j => omega
  | exitRed j _ _ => omega
  | exitBlue j _ _ => omega

theorem blue_axis_outcome {x y : Nat} {v : Vertex nr nb P} (h : L.Normal x y v)
    (hx : x = 0) (i : Fin nb) (hy : y = i.val+1) : v = .blueSpine i := by
  cases h with
  | atRoot => omega
  | blueAxis j => congr; exact Fin.ext (by omega)
  | redAxis j => omega
  | exitRed j _ _ => omega
  | exitBlue j _ _ => omega

theorem pure_red_singleton (i : Fin nr) (v : Vertex nr nb P) :
    Path L.Red L.Blue .root (i.val+1) 0 v ↔ v = .redSpine i := by
  constructor
  · intro h
    exact L.red_axis_outcome (L.normal_of_path h) rfl i rfl
  · rintro rfl
    exact L.axis_red i

theorem pure_blue_singleton (i : Fin nb) (v : Vertex nr nb P) :
    Path L.Red L.Blue .root 0 (i.val+1) v ↔ v = .blueSpine i := by
  constructor
  · intro h
    exact L.blue_axis_outcome (L.normal_of_path h) rfl i rfl
  · rintro rfl
    exact L.axis_blue i

end Layout

/-- The exact integer arithmetic of a source of one exit color.
Deleted/deactivated ports need not be renumbered. -/
theorem same_color_source {R B : P → P → Prop} {n c : Nat}
    (depth : Fin c → Fin n) (lane : Fin c → Run R B) (enabled : Fin c → Prop)
    (hdepth : ∀ i j, i.val < j.val → (depth i).val < (depth j).val)
    (horder : ∀ i j, i.val < j.val → (lane j).len ≤ (lane i).len)
    {i k : Fin c} {t r b : Nat} {v : P}
    (ht : t < (lane i).len) (_hk : enabled k) (hr : r = t)
    (hb : (depth k).val+1+b = (depth i).val+1)
    (hp : Path R B (lane k).head r b v) : k = i ∧ v = (lane i).item ⟨t,ht⟩ := by
  subst r
  have hnotlate : ¬ i.val < k.val := by
    intro h
    have hd := hdepth i k h
    omega
  have hnotearly : ¬ k.val < i.val := by
    intro h
    have hd := hdepth k i h
    have hl := horder k i h
    have hb0 := ((lane k).rigidity hp (by omega)).1
    omega
  have hk' : k = i := Fin.ext (by omega)
  subst k
  exact ⟨rfl, ((lane i).rigidity hp ht).2⟩

/-- Exact enum: use explicit inverses to rule out spare graph states. -/
structure Labels (P : Type u) (n : Nat) where
  toFin : P → Fin n
  ofFin : Fin n → P
  from_to : ∀ v, ofFin (toFin v) = v
  to_from : ∀ i, toFin (ofFin i) = i

theorem Labels.inj {n : Nat} (E : Labels P n) {v w : P} (h : E.toFin v = E.toFin w) :
    v = w := by
  have hh := congrArg E.ofFin h
  simpa only [E.from_to] using hh

def Vertex.labels {nr nb C : Nat} (E : Labels P C) :
    Labels (Vertex nr nb P) (1+(nr+(nb+C))) where
  toFin
    | .root => Fin.castAdd (nr+(nb+C)) (⟨0,by omega⟩ : Fin 1)
    | .redSpine i => Fin.natAdd 1 (Fin.castAdd (nb+C) i)
    | .blueSpine i => Fin.natAdd 1 (Fin.natAdd nr (Fin.castAdd C i))
    | .core v => Fin.natAdd 1 (Fin.natAdd nr (Fin.natAdd nb (E.toFin v)))
  ofFin := Fin.addCases
    (fun _ => .root)
    (Fin.addCases Vertex.redSpine
      (Fin.addCases Vertex.blueSpine (fun i => .core (E.ofFin i))))
  from_to v := by cases v <;> simp [Fin.addCases_left, Fin.addCases_right, E.from_to]
  to_from i := by
    refine Fin.addCases ?_ (Fin.addCases ?_ (Fin.addCases ?_ ?_)) i
    · intro j
      have j0 : j = (⟨0,by omega⟩ : Fin 1) := Fin.ext (by have := j.isLt; omega)
      subst j
      simp [Fin.addCases_left]
    · intro j
      simp [Fin.addCases_left, Fin.addCases_right]
    · intro j
      simp [Fin.addCases_left, Fin.addCases_right]
    · intro j
      simp [Fin.addCases_left, Fin.addCases_right, E.to_from]

noncomputable def graphOf {n : Nat} (E : Labels P n)
    (R B : P → P → Prop) : ILR.Graph n := by
  classical
  exact ⟨fun u v => decide (R (E.ofFin u) (E.ofFin v)),
    fun u v => decide (B (E.ofFin u) (E.ofFin v))⟩

@[simp] theorem graphOf_red {n : Nat} (E : Labels P n) (R B : P → P → Prop) (i j) :
    (graphOf E R B).red i j = true ↔ R (E.ofFin i) (E.ofFin j) := by
  classical
  simp [graphOf]

@[simp] theorem graphOf_blue {n : Nat} (E : Labels P n) (R B : P → P → Prop) (i j) :
    (graphOf E R B).blue i j = true ↔ B (E.ofFin i) (E.ofFin j) := by
  classical
  simp [graphOf]

def pin {n : Nat} (root : Fin n) : ILR.InputSupport n := ⟨ILR.single root,ILR.empty⟩

def pinnedInputs {n : Nat} (root : Fin n) : ILR.Inputs n 1 := fun _ => pin root

@[simp] theorem pinned_inputs_red {n : Nat} (root : Fin n) (i : Fin 1) :
    (pinnedInputs root i).red = ILR.single root := rfl
@[simp] theorem pinned_inputs_blue {n : Nat} (root : Fin n) (i : Fin 1) :
    (pinnedInputs root i).blue = ILR.empty := rfl

theorem no_empty_walk (G : ILR.Graph n) {i j : Nat} {v : Fin n} :
    ILR.Walk G ILR.empty i j v → False := by
  intro h
  induction h with
  | start h => exact Bool.noConfusion h
  | red _ _ ih => exact ih
  | blue _ _ ih => exact ih

theorem walk_of_path {n : Nat} (E : Labels P n) (R B : P → P → Prop)
    {s v : P} {x y : Nat} (p : Path R B s x y v) :
    ILR.Walk (graphOf E R B) (ILR.single (E.toFin s)) x y (E.toFin v) := by
  induction p with
  | nil => exact ILR.Walk.start (by simp [ILR.single])
  | red _ he ih =>
    exact ih.red ((graphOf_red E R B _ _).2 (by simpa only [E.from_to] using he))
  | blue _ he ih =>
    exact ih.blue ((graphOf_blue E R B _ _).2 (by simpa only [E.from_to] using he))

theorem path_of_walk {n : Nat} (E : Labels P n) (R B : P → P → Prop)
    {s : P} {v : Fin n} {x y : Nat}
    (p : ILR.Walk (graphOf E R B) (ILR.single (E.toFin s)) x y v) :
    Path R B s x y (E.ofFin v) := by
  induction p with
  | @start v hv =>
    have hvv : v = E.toFin s := of_decide_eq_true hv
    subst v
    simpa only [E.from_to] using (Path.nil : Path R B s 0 0 s)
  | red _ he ih => exact ih.red ((graphOf_red E R B _ _).1 he)
  | blue _ he ih => exact ih.blue ((graphOf_blue E R B _ _).1 he)

/-- Includes precisely one red input edge. There is no blue input path. -/
theorem pinned_input_iff {n : Nat} (E : Labels P n) (R B : P → P → Prop)
    (root : P) (x y : Nat) (v : P) :
    ILR.inputSet (graphOf E R B) (pin (E.toFin root)) (x+1) y (E.toFin v) = true ↔
      Path R B root x y v := by
  rw [ILR.inputSet_iff_walk]
  constructor
  · intro h
    cases h with
    | red h => simpa only [E.from_to] using path_of_walk E R B h
    | blue h => exact False.elim (no_empty_walk _ h)
  · exact fun h => ILR.InputWalk.red (walk_of_path E R B h)

theorem pinned_no_red {n : Nat} (E : Labels P n) (R B : P → P → Prop)
    (root : P) (y : Nat) (v : Fin n) :
    ILR.inputSet (graphOf E R B) (pin (E.toFin root)) 0 y v = false := by
  cases h : ILR.inputSet (graphOf E R B) (pin (E.toFin root)) 0 y v with
  | false => rfl
  | true =>
    have p := (ILR.inputSet_iff_walk _ _ _ _ _).1 h
    cases p with
    | blue h => exact False.elim (no_empty_walk _ h)

/-- A physical unique endpoint is an actual singleton FM-II input support. -/
theorem pinned_point_iff {n : Nat} (E : Labels P n) (R B : P → P → Prop)
    (root : P) (x y : Nat) (v : P) :
    ILR.IsPoint (ILR.inputSet (graphOf E R B) (pin (E.toFin root)) (x+1) y) (E.toFin v) ↔
      (∀ w, Path R B root x y w ↔ w = v) := by
  have one (w : P) : ILR.single (E.toFin v) (E.toFin w) = true ↔ w = v := by
    change decide (E.toFin w = E.toFin v) = true ↔ _
    simp only [decide_eq_true_eq]
    exact ⟨E.inj,congrArg E.toFin⟩
  constructor
  · intro h w
    rw [← pinned_input_iff E R B root, h, one]
  · intro h j
    rw [← E.to_from j]
    exact Bool.eq_iff_iff.mpr
      ((pinned_input_iff E R B root x y _).trans ((h _).trans (one _).symm))

end ILR.G2Pinned

#print axioms ILR.G2Pinned.Run.singleton_iff
#print axioms ILR.G2Pinned.Layout.path_iff_normal
#print axioms ILR.G2Pinned.Layout.pure_red_singleton
#print axioms ILR.G2Pinned.Layout.pure_blue_singleton
#print axioms ILR.G2Pinned.same_color_source
#print axioms ILR.G2Pinned.Vertex.labels
#print axioms ILR.G2Pinned.pinned_inputs_red
#print axioms ILR.G2Pinned.pinned_inputs_blue
#print axioms ILR.G2Pinned.pinned_input_iff
#print axioms ILR.G2Pinned.pinned_no_red
#print axioms ILR.G2Pinned.pinned_point_iff

