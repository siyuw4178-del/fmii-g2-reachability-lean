import ILR.GraphLemmas
import G1Clock

/-! Actual finite-matrix graph transport for G1 W1's eight-control clock.
Only the exact lower construction is covered; the universal Landau upper
envelope and the asymptotic Landau theorem are not imported by assumption. -/
namespace ILR.G1Clock

variable {r : Nat} {q : Fin r → Nat}

theorem ndMap {α β : Type} {L : List α} {f : α → β}
    (inj : ∀ a b, f a=f b → a=b) (nd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨no,tl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tl⟩
    intro mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    have same := inj b a eq
    exact no (same ▸ hb)

theorem ndAppend {α : Type} {L M : List α}
    (nl : L.Nodup) (nm : M.Nodup) (away : ∀ x∈L, x∉M) :
    (L++M).Nodup := by
  induction L with
  | nil => exact nm
  | cons x L ih =>
    rw [List.cons_append,List.nodup_cons]
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp nl
    refine ⟨?_,ih hL (fun z hz => away z (List.mem_cons_of_mem _ hz))⟩
    intro mem
    rcases List.mem_append.mp mem with ll|rr
    · exact hx ll
    · exact away x List.mem_cons_self rr

theorem ndFinRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro e
      obtain ⟨s,_,he⟩ := List.mem_map.mp e
      exact Fin.succ_ne_zero s he
    · exact ndMap (fun a b e => Fin.succ_inj.mp e) ih

theorem getInj {α : Type} {L : List α} (nd : L.Nodup) :
    ∀ i j : Fin L.length, L.get i = L.get j → i=j := by
  induction L with
  | nil => intro i; exact Fin.elim0 i
  | cons x L ih =>
    obtain ⟨no,tl⟩ := List.nodup_cons.mp nd
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j
      change x=L.get j at h
      exact (no (h ▸ List.get_mem L j)).elim
    · rename_i i
      change L.get i=x at h
      exact (no (h ▸ List.get_mem L i)).elim
    · rename_i i j
      change L.get i=L.get j at h
      exact Fin.succ_inj.mpr (ih tl i j h)

def bankTag (u : Vertex q) : Option (Fin r) :=
  match u with
  | .phase i _ => some i
  | _ => none

def bankList (q : Fin r → Nat) (i : Fin r) : List (Vertex q) :=
  (List.finRange (q i)).map (Vertex.phase i)

def controls (q : Fin r → Nat) : List (Vertex q) :=
  [.a,.b,.c,.s,.z,.guard,.h,.w]

def labels (q : Fin r → Nat) : List (Vertex q) :=
  controls q ++ (List.finRange r).flatMap (bankList q)

def cost (q : Fin r → Nat) : Nat :=
  8 + ((List.finRange r).map q).sum

theorem cost_length (q : Fin r → Nat) : (labels q).length = cost q := by
  simp [labels,controls,List.length_flatMap,bankList,cost]
  change ((List.finRange r).map q).sum+8=8+((List.finRange r).map q).sum
  omega

private theorem tagOfBank (i : Fin r) {u : Vertex q} (h : u∈bankList q i) :
    bankTag u = some i := by
  obtain ⟨t,_,he⟩ := List.mem_map.mp h
  rw [← he]
  rfl

private theorem bankNodup (L : List (Fin r)) (nd : L.Nodup) :
    (L.flatMap (bankList q)).Nodup := by
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨no,tl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply ndAppend
    · exact ndMap (fun a b e => by cases e; rfl) (ndFinRange _)
    · exact ih tl
    · intro u hl hr
      obtain ⟨m,mem,hu⟩ := List.mem_flatMap.mp hr
      have he := (tagOfBank l hl).symm.trans (tagOfBank m hu)
      exact no ((Option.some.inj he) ▸ mem)

theorem labelsNodup (q : Fin r → Nat) : (labels q).Nodup := by
  unfold labels
  apply ndAppend
  · simp [controls]
  · exact bankNodup _ (ndFinRange _)
  · intro u hc hb
    obtain ⟨k,_,hu⟩ := List.mem_flatMap.mp hb
    have htag := tagOfBank k hu
    simp [controls] at hc
    rcases hc with eq|eq|eq|eq|eq|eq|eq|eq <;> subst u <;> cases htag

theorem labelsAll (q : Fin r → Nat) (u : Vertex q) : u∈labels q := by
  cases u with
  | phase bank off =>
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨bank,by simp [List.finRange],List.mem_map.mpr ⟨off,by simp [List.finRange],rfl⟩⟩
  | _ => simp [labels,controls]

def decodeVertex (q : Fin r → Nat) (v : Fin (cost q)) : Vertex q :=
  (labels q).get (Fin.cast (cost_length q).symm v)

theorem decodeInjective (q : Fin r → Nat) (u v : Fin (cost q))
    (eq : decodeVertex q u = decodeVertex q v) : u=v := by
  have e := getInj (labelsNodup q) _ _ eq
  exact Fin.ext (congrArg (fun z : Fin (labels q).length => z.val) e)

theorem decodeSurjective (q : Fin r → Nat) (target : Vertex q) :
    ∃ v : Fin (cost q), decodeVertex q v=target := by
  obtain ⟨i,eq⟩ := List.get_of_mem (labelsAll q target)
  refine ⟨Fin.cast (cost_length q) i,?_⟩
  unfold decodeVertex
  have hc : Fin.cast (cost_length q).symm (Fin.cast (cost_length q) i) = i := Fin.ext rfl
  rwa [hc]

noncomputable def graph (q : Fin r → Nat) : ILR.Graph (cost q) := by
  classical
  exact
    { red := fun x y => decide (Red q (decodeVertex q x) (decodeVertex q y))
      blue := fun x y => decide (Blue q (decodeVertex q x) (decodeVertex q y)) }

theorem red_iff (u v : Fin (cost q)) :
    (graph q).red u v = true ↔ Red q (decodeVertex q u) (decodeVertex q v) := by
  simp only [graph,decide_eq_true_eq]

theorem blue_iff (u v : Fin (cost q)) :
    (graph q).blue u v = true ↔ Blue q (decodeVertex q u) (decodeVertex q v) := by
  simp only [graph,decide_eq_true_eq]

/-- Only a, b, c, s have no private channel. The main input enters only a. -/
def privateOk (v : Vertex q) : Prop := v≠.a ∧ admissible v

noncomputable def inputs (q : Fin r → Nat) : ILR.Inputs (cost q) (1+cost q) := by
  classical
  exact fun k =>
    { red := fun v => decide
        ((k.val=0 ∧ decodeVertex q v=.a) ∨ (k.val=v.val+1 ∧ privateOk (decodeVertex q v)))
      blue := empty }

theorem redSeed_iff (k : Fin (1+cost q)) (v : Fin (cost q)) :
    (inputs q k).red v=true ↔
      (k.val=0 ∧ decodeVertex q v=.a) ∨ (k.val=v.val+1 ∧ privateOk (decodeVertex q v)) := by
  simp only [inputs,decide_eq_true_eq]

theorem projectWalk {U : Support (cost q)} {i j : Nat} {v : Fin (cost q)}
    (f : ILR.Walk (graph q) U i j v) :
    ∃ u : Fin (cost q), U u=true ∧ Walk q (decodeVertex q u) i j (decodeVertex q v) := by
  induction f with
  | @start v h => exact ⟨v,h,.init⟩
  | red f e ih =>
    obtain ⟨u,hu,w⟩ := ih
    exact ⟨u,hu,w.red ((red_iff _ _).mp e)⟩
  | blue f e ih =>
    obtain ⟨u,hu,w⟩ := ih
    exact ⟨u,hu,w.blue ((blue_iff _ _).mp e)⟩

theorem liftWalk {U : Support (cost q)} {u : Fin (cost q)} (hu : U u=true)
    {i j : Nat} {target : Vertex q} (f : Walk q (decodeVertex q u) i j target) :
    ∀ v, decodeVertex q v=target → ILR.Walk (graph q) U i j v := by
  induction f with
  | init =>
    intro v eq
    have he := decodeInjective q v u eq
    subst v
    exact .start hu
  | @red i j prev target f e ih =>
    intro v eq
    obtain ⟨w,he⟩ := decodeSurjective q prev
    exact .red (ih w he) ((red_iff _ _).mpr (by simpa only [he,eq] using e))
  | @blue i j prev target f e ih =>
    intro v eq
    obtain ⟨w,he⟩ := decodeSurjective q prev
    exact .blue (ih w he) ((blue_iff _ _).mpr (by simpa only [he,eq] using e))

/-- True strong connectivity of the finite state graph: no input pseudo-state. -/
theorem graphStrong (hq : ∀ bank, 2 ≤ q bank) (hr : 0<r) :
    ∀ u v : Fin (cost q), ∃ i j, ILR.Walk (graph q) (single u) i j v := by
  intro u v
  obtain ⟨i,j,f⟩ := strongAbstract hq hr (decodeVertex q u) (decodeVertex q v)
  exact ⟨i,j,liftWalk (by simp [single]) f v rfl⟩


private theorem mainSeed_iff (v : Fin (cost q)) :
    (inputs q 0).red v=true ↔ decodeVertex q v=.a := by
  rw [redSeed_iff]
  constructor
  · rintro (⟨_,h⟩|⟨impossible,_⟩)
    · exact h
    · change 0=v.val+1 at impossible
      omega
  · exact fun h => .inl ⟨rfl,h⟩

private def ownChannel (v : Fin (cost q)) : Fin (1+cost q) :=
  ⟨v.val+1,by have := v.isLt; omega⟩

theorem privatePoint (v : Fin (cost q)) (ok : privateOk (decodeVertex q v)) :
    IsPoint (inputSet (graph q) (inputs q (ownChannel v)) 1 0) v := by
  intro z
  change (inputs q (ownChannel v)).red z = single v z
  apply Bool.eq_iff_iff.mpr
  rw [redSeed_iff]
  constructor
  · rintro (⟨neq,_⟩|⟨eq,_⟩)
    · change v.val+1=0 at neq
      omega
    · change v.val+1=z.val+1 at eq
      exact by simp [single,show z=v from Fin.ext (by omega)]
  · intro h
    have eq : z=v := by simpa [single] using h
    subst z
    exact .inr ⟨rfl,ok⟩

theorem projectInput {k : Fin (1+cost q)} {i j : Nat} {v : Fin (cost q)}
    (f : ILR.InputWalk (graph q) (inputs q k) i j v) :
    ∃ u : Fin (cost q), ∃ a : Nat, i=a+1 ∧ (inputs q k).red u=true ∧
      Walk q (decodeVertex q u) a j (decodeVertex q v) := by
  cases f with
  | red w =>
    obtain ⟨u,hu,t⟩ := projectWalk w
    exact ⟨u,_,rfl,hu,t⟩
  | blue w =>
    obtain ⟨u,hu,t⟩ := projectWalk w
    change false=true at hu
    cases hu

theorem liftInput {k : Fin (1+cost q)} {i j : Nat} {u v : Fin (cost q)}
    (hu : (inputs q k).red u=true) {t : Vertex q}
    (f : Walk q (decodeVertex q u) i j t) (e : decodeVertex q v=t) :
    ILR.InputWalk (graph q) (inputs q k) (i+1) j v :=
  ILR.InputWalk.red (liftWalk hu f v e)

private theorem admissibleSeed {k : Fin (1+cost q)} {u : Fin (cost q)}
    (h : (inputs q k).red u=true) : admissible (decodeVertex q u) := by
  rcases (redSeed_iff k u).mp h with ⟨_,eq⟩|⟨_,ok⟩
  · simp [eq,admissible]
  · exact ok.2

private theorem mainPoint {i j : Nat} {v : Fin (cost q)}
    (f : Walk q .a i j (decodeVertex q v))
    (only : ∀ t, Walk q .a i j t → t=decodeVertex q v) :
    IsPoint (inputSet (graph q) (inputs q 0) (i+1) j) v := by
  obtain ⟨u,eq⟩ := decodeSurjective q .a
  have hu := (mainSeed_iff u).mpr eq
  have f' : Walk q (decodeVertex q u) i j (decodeVertex q v) := by rwa [eq]
  have w := liftInput (v:=v) hu f' rfl
  have hit := inputWalk_sound (graph q) (inputs q 0) w
  intro z
  by_cases same : z=v
  · subst z
    simpa [single] using hit
  · have no : inputSet (graph q) (inputs q 0) (i+1) j z ≠ true := by
      intro h
      obtain ⟨seed,d,hd,hs,ft⟩ := projectInput (inputWalk_complete _ _ _ _ _ h)
      have src := (mainSeed_iff seed).mp hs
      have time : d=i := by omega
      rw [src,time] at ft
      exact same (decodeInjective q z v (only _ ft))
    cases zz : inputSet (graph q) (inputs q 0) (i+1) j z with
    | false => simp [single,same]
    | true => exact (no zz).elim

private theorem forceLower (hq : ∀ l, 2 ≤ q l) (N : Nat)
    (h : IsReachableIn (graph q) (inputs q) N) : period q+4 ≤ N := by
  obtain ⟨s,hs⟩ := decodeSurjective q .s
  obtain ⟨k,i,j,_,le,pt⟩ := h.2 s
  by_cases hb : period q+4≤N
  · exact hb
  obtain ⟨u,a,hr,hu,w⟩ := projectInput (inputWalk_complete _ _ _ _ _ pt.hit)
  rw [hs] at w
  have early : a+j.val+1 < period q+4 := by omega
  have f := (releaseAndBarrier hq).2.2 _ (admissibleSeed hu) _ _ early w
  obtain ⟨z,hz⟩ := decodeSurjective q .w
  have shadow : ILR.InputWalk (graph q) (inputs q k) i.val j.val z := by
    rw [hr]
    exact liftInput hu f hz
  have hit := inputWalk_sound (graph q) (inputs q k) shadow
  rw [pt z] at hit
  have equal : z=s := by simpa [single] using hit
  obtain ⟨⟩ : (Vertex.w : Vertex q)=.s := hz.symm.trans (equal ▸ hs)
  done

private theorem constructUpper (hq : ∀ l, 2 ≤ q l) (N : Nat)
    (le : period q+4≤N) : IsReachableIn (graph q) (inputs q) N := by
  refine ⟨by omega,?_⟩
  intro v
  by_cases priv : privateOk (decodeVertex q v)
  · exact ⟨ownChannel v,⟨1,by omega⟩,⟨0,by omega⟩,
      by change 0<1+0; decide,by change 1+0≤N; omega,privatePoint v priv⟩
  let mainWitness (i j : Nat) (hlen : i+1+j≤N)
      (f : Walk q .a i j (decodeVertex q v))
      (only : ∀ t, Walk q .a i j t → t=decodeVertex q v) :=
    (⟨0,⟨i+1,by omega⟩,⟨j,by omega⟩,by change 0<i+1+j; omega,hlen,mainPoint f only⟩ :
      ∃ (k : Fin (1+cost q)) (a b : Fin (N+1)), 0<a.val+b.val ∧ a.val+b.val≤N ∧
        IsPoint (inputSet (graph q) (inputs q k) a.val b.val) v)
  cases hv : decodeVertex q v with
  | a =>
    apply mainWitness 0 0 (by omega)
    · rw [hv]; exact .init
    · intro t f; rw [hv]; exact seedAOnly f
  | b =>
    apply mainWitness 0 1 (by omega)
    · rw [hv]; exact Walk.init.blue .ab
    · intro t f; rw [hv]; exact earlyBOnly f
  | c =>
    apply mainWitness 1 1 (by omega)
    · rw [hv]; exact (Walk.init.blue .ab).red .bc
    · intro t f; rw [hv]; exact earlyCOnly f
  | s =>
    apply mainWitness (period q+1) 2 (by omega)
    · rw [hv]; exact (releaseAndBarrier hq).1
    · intro t f; rw [hv]; exact (releaseAndBarrier hq).2.1 t f
  | _ => exact (priv (by simp [hv,privateOk,admissible])).elim

/-- Actual full-state exact LRI, for the literal W1 state cost 8 + sum q.
No padding, optimization of the Landau function, or ambient upper bound
is hidden among the premises. -/
theorem exactGraphLRI (hq : ∀ l, 2 ≤ q l) (N : Nat) :
    IsReachableIn (graph q) (inputs q) N ↔ period q+4≤N :=
  ⟨forceLower hq N,constructUpper hq N⟩

theorem rankTwoCycles : ∃ u v : Fin (cost q),
    ILR.Walk (graph q) (single u) 1 0 u ∧
    ILR.Walk (graph q) (single v) 1 3 v := by
  obtain ⟨u,hu⟩ := decodeSurjective q .c
  obtain ⟨v,hv⟩ := decodeSurjective q .a
  have Cu : Walk q (decodeVertex q u) 1 0 .c := by
    rw [hu]; exact Walk.init.red .cc
  have Cv : Walk q (decodeVertex q v) 1 3 .a := by
    rw [hv]; exact (((Walk.init.blue .ab).red .bc).blue .cs).blue .sa
  exact ⟨u,v,liftWalk (by simp [single]) Cu u hu,liftWalk (by simp [single]) Cv v hv⟩

theorem completeStrongFamily (hq : ∀ l, 2 ≤ q l) (hr : 0<r) :
    (∀ u v : Fin (cost q), ∃ i j, ILR.Walk (graph q) (single u) i j v) ∧
    (∀ N, IsReachableIn (graph q) (inputs q) N ↔ period q+4≤N) :=
  ⟨graphStrong hq hr,exactGraphLRI hq⟩

end ILR.G1Clock

#print axioms ILR.G1Clock.labelsNodup
#print axioms ILR.G1Clock.decodeInjective
#print axioms ILR.G1Clock.decodeSurjective
#print axioms ILR.G1Clock.graphStrong

#print axioms ILR.G1Clock.exactGraphLRI
#print axioms ILR.G1Clock.rankTwoCycles
#print axioms ILR.G1Clock.completeStrongFamily
