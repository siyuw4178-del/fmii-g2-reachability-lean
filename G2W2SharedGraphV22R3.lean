import G2W2BouquetPaidV21R1
import G1Graph

/-! G2/W2 §2.2, literally the common blue-fed red chain, deleted-entry
rule, finite blue-start mask, real two-state clock and its target.
The independent-clock gate G2Gate is not reused as a substitute. -/
namespace ILR.G2W2SharedV22

variable {m : Nat}

structure Spec (m : Nat) where
  a : Fin m→Nat
  b : Fin m→Nat
  r : Fin m→Nat
  q : Fin m→Nat
  A : Nat
  T : Nat

def sizePetal (D : Spec m) (k : Fin m) :=
  G2W2ActualBouquetV21.cost (D.a k) (D.b k) (D.r k)

noncomputable def graphPetal (D : Spec m) (k : Fin m) : Graph (sizePetal D k) :=
  G2W2ActualBouquetV21.graph (D.a k) (D.b k) (D.r k)

inductive State (D : Spec m) where
  | clock0 | clock1 | target
  | feed (x : Fin D.A)
  | mask (x : Fin (2*D.T))
  | petal (k : Fin m) (v : Fin (sizePetal D k))

variable {D : Spec m}

def phi (D : Spec m) (k : Fin m) (v : Fin (sizePetal D k)) : Int :=
  let e := G2W2ActualBouquetV21.decode v
  ((D.a k : Int)*(G2W2ActualBouquetV21.prefixB e : Int) -
    (G2W2ActualBouquetV21.prefixR e : Int)) % (D.q k : Int)

def inSpectrum (D : Spec m) (k : Fin m) (z : Int) : Prop :=
  ∃ v : Fin (sizePetal D k), phi D k v=z % (D.q k : Int)

def xi (D : Spec m) (k : Fin m) (x : Fin D.A) (v : Fin (sizePetal D k)) : Int :=
  (D.a k : Int)-1-(x.val : Int)-phi D k v

def Jump (D : Spec m) (k : Fin m) (x : Fin D.A) (v : Fin (sizePetal D k)) : Prop :=
  x.val<D.a k ∧ ¬ inSpectrum D k (-xi D k x v)

def maskRed (x : Nat) : Prop := x=0 ∨ x%2=1

def RedArc : State D→State D→Prop
  | .clock0,.clock1 => True
  | .feed x,.feed y => y.val=x.val+1
  | .feed x,.petal k v => Jump D k x v
  | .mask x,.mask y => y.val=x.val+1 ∧ maskRed x.val
  | .petal k u,z => ∃ v : Fin (sizePetal D k), z=.petal k v ∧ (graphPetal D k).red u v=true
  | _,_ => False

def BlueArc : State D→State D→Prop
  | .clock1,.clock0 => True
  | .clock0,.target => True
  | .mask x,.mask y => y.val=x.val+1 ∧ ¬maskRed x.val
  | .petal k u,z => ∃ v : Fin (sizePetal D k), z=.petal k v ∧ (graphPetal D k).blue u v=true
  | _,_ => False

def Private : State D→Prop
  | .clock0 | .clock1 | .target => False
  | _ => True

def Control (D : Spec m) : List (State D) := [.clock0,.clock1,.target]
def Feeds (D : Spec m) : List (State D) := (List.finRange D.A).map State.feed
def Masks (D : Spec m) : List (State D) := (List.finRange (2*D.T)).map State.mask
def petalList (D : Spec m) (k : Fin m) : List (State D) :=
  (List.finRange (sizePetal D k)).map (State.petal k)

def labels (D : Spec m) : List (State D) :=
  Control D++(Feeds D++(Masks D++(List.finRange m).flatMap (petalList D)))

def cost (D : Spec m) : Nat := 3+D.A+2*D.T+((List.finRange m).map (sizePetal D)).sum

theorem labels_cost (D : Spec m) : (labels D).length=cost D := by
  simp [labels,Control,Feeds,Masks,petalList,cost,List.length_flatMap]
  let z := ((List.finRange m).map (sizePetal D)).sum
  change D.A+(2*D.T+z)+1+1+1=3+D.A+2*D.T+z
  omega

theorem exact_state_formula (D : Spec m) (hb : ∀ k, 0<D.b k) :
    cost D=3+D.A+2*D.T+((List.finRange m).map (fun k => D.a k+D.b k+D.r k)).sum := by
  have e : sizePetal D=(fun k => D.a k+D.b k+D.r k) := funext (fun k =>
    G2W2ActualBouquetV21.exact_vertex_cost _ _ _ (hb k))
  unfold cost
  rw [e]

private def kind : State D→Nat
  | .clock0 | .clock1 | .target => 0
  | .feed _ => 1
  | .mask _ => 2
  | .petal k _ => 3+k.val

private theorem control_kind {z : State D} (p : z∈Control D) : kind z=0 := by
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl <;> rfl

private theorem feed_kind {z : State D} (p : z∈Feeds D) : kind z=1 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
  rfl

private theorem mask_kind {z : State D} (p : z∈Masks D) : kind z=2 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
  rfl

private theorem petal_kind {z : State D} {k : Fin m} (p : z∈petalList D k) : kind z=3+k.val := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
  rfl

private theorem petal_past {z : State D} (p : z∈(List.finRange m).flatMap (petalList D)) :
    3≤kind z := by
  obtain ⟨k,_,u⟩ := List.mem_flatMap.mp p
  rw [petal_kind u]
  omega

private theorem petals_nodup (L : List (Fin m)) (nd : L.Nodup) : (L.flatMap (petalList D)).Nodup := by
  induction L with
  | nil => simp
  | cons k L ih =>
    obtain ⟨no,tl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply G1Clock.ndAppend
    · exact G1Clock.ndMap (fun _ _ e => by cases e; rfl) (G1Clock.ndFinRange _)
    · exact ih tl
    · intro z hk hL
      obtain ⟨j,hj,zi⟩ := List.mem_flatMap.mp hL
      have ex := (petal_kind hk).symm.trans (petal_kind zi)
      have kj : k=j := Fin.ext (by omega)
      exact no (kj ▸ hj)

theorem labels_nodup (D : Spec m) : (labels D).Nodup := by
  unfold labels
  apply G1Clock.ndAppend
  · simp [Control]
  · apply G1Clock.ndAppend
    · exact G1Clock.ndMap (fun _ _ e => by cases e; rfl) (G1Clock.ndFinRange _)
    · apply G1Clock.ndAppend
      · exact G1Clock.ndMap (fun _ _ e => by cases e; rfl) (G1Clock.ndFinRange _)
      · exact petals_nodup _ (G1Clock.ndFinRange _)
      · intro z a b
        have h := mask_kind a
        have e := petal_past b
        omega
    · intro z a b
      have h := feed_kind a
      rcases List.mem_append.mp b with b|b
      · have e := mask_kind b
        omega
      · have e := petal_past b
        omega
  · intro z a b
    have h := control_kind a
    rcases List.mem_append.mp b with b|b
    · have e := feed_kind b
      omega
    · rcases List.mem_append.mp b with b|b
      · have e := mask_kind b
        omega
      · have e := petal_past b
        omega

theorem labels_all (D : Spec m) (v : State D) : v∈labels D := by
  cases v with
  | clock0 => simp [labels,Control]
  | clock1 => simp [labels,Control]
  | target => simp [labels,Control]
  | feed i =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩))))
  | mask i =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩))))))
  | petal k v =>
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨k,by simp [List.finRange],List.mem_map.mpr ⟨v,by simp [List.finRange],rfl⟩⟩))))))

def decode (D : Spec m) (v : Fin (cost D)) : State D :=
  (labels D).get (Fin.cast (labels_cost D).symm v)

theorem decode_inj (D : Spec m) {u v : Fin (cost D)} (e : decode D u=decode D v) : u=v := by
  have h := G1Clock.getInj (labels_nodup D) _ _ e
  exact Fin.ext (congrArg (fun z : Fin (labels D).length => z.val) h)

theorem decode_surj (D : Spec m) (v : State D) : ∃ u, decode D u=v := by
  obtain ⟨i,e⟩ := List.get_of_mem (labels_all D v)
  refine ⟨Fin.cast (labels_cost D) i,?_⟩
  unfold decode
  have eq : Fin.cast (labels_cost D).symm (Fin.cast (labels_cost D) i)=i := Fin.ext rfl
  rwa [eq]

noncomputable def index (D : Spec m) (v : State D) : Fin (cost D) :=
  Classical.choose (decode_surj D v)

@[simp] theorem decode_index (D : Spec m) (v : State D) : decode D (index D v)=v :=
  Classical.choose_spec (decode_surj D v)

noncomputable def graph (D : Spec m) : Graph (cost D) := by
  classical
  exact ⟨fun u v => decide (RedArc (decode D u) (decode D v)),
    fun u v => decide (BlueArc (decode D u) (decode D v))⟩

theorem actual_red (D : Spec m) (u v : Fin (cost D)) :
    (graph D).red u v=true ↔ RedArc (decode D u) (decode D v) := by
  simp [graph]

theorem actual_blue (D : Spec m) (u v : Fin (cost D)) :
    (graph D).blue u v=true ↔ BlueArc (decode D u) (decode D v) := by
  simp [graph]

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.exact_state_formula
#print axioms ILR.G2W2SharedV22.decode_surj
#print axioms ILR.G2W2SharedV22.decode_inj
#print axioms ILR.G2W2SharedV22.actual_red
#print axioms ILR.G2W2SharedV22.actual_blue
