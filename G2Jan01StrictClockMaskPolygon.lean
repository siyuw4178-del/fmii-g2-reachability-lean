import G2Jan01StrictClockMaskComplete

namespace ILR.G2Jan01.Strict.ClockMask
open ILR.G2Jan01.Sparse
variable {base T pad : Nat}

/-- Read the red spine forward, the mask backward; the small clock is
inserted between d and the first spine vertex. The private blue edges
are actual nested ladder chords. -/
def polygonKey (base T pad v : Nat) : Nat :=
  if v<maskStart base T pad then v else cost base T pad-1-(v-maskStart base T pad)

theorem key_bound (v : Fin (cost base T pad)) : polygonKey base T pad v.val<cost base T pad := by
  unfold polygonKey
  split <;> have := v.isLt <;> unfold cost at * <;> omega

theorem key_inj : Function.Injective (fun v : Fin (cost base T pad)=>polygonKey base T pad v.val) := by
  intro u v e
  apply Fin.ext
  change polygonKey base T pad u.val=polygonKey base T pad v.val at e
  unfold polygonKey at e
  have := u.isLt
  have := v.isLt
  unfold cost at *
  split_ifs at e <;> omega

def Span (base T pad a b : Nat) : Prop :=
  a+1=b ∨ (a=1 ∧ b=cost base T pad-1) ∨ (a=2 ∧ b=6) ∨
  ∃ k≤T,a=port base k ∧ b=cost base T pad-1-maskEntry k

theorem span_order (hb : 4≤base) (s : Span base T pad a b) : a<b := by
  unfold Span at s
  rcases s with s|s|s|⟨k,kt,s,t⟩
  all_goals try omega
  all_goals try (simp only [cost,maskStart,port] at *; omega)
  simp only [port,cost,maskStart] at s t
  unfold maskEntry at t
  split at t <;> omega

theorem red_span (hb : 4≤base) (u v : Fin (cost base T pad))
    (h : (graph base T pad).red u v=true) :
    Span base T pad (polygonKey base T pad u.val) (polygonKey base T pad v.val) ∨
    Span base T pad (polygonKey base T pad v.val) (polygonKey base T pad u.val) := by
  rw [actual_red] at h
  unfold RedArc at h
  have hu := u.isLt
  have hv := v.isLt
  unfold Span polygonKey
  rcases h with h|h|h|h|h|h <;> unfold cost maskStart at * <;> split_ifs <;> omega

theorem blue_span (hb : 4≤base) (u v : Fin (cost base T pad))
    (h : (graph base T pad).blue u v=true) :
    Span base T pad (polygonKey base T pad u.val) (polygonKey base T pad v.val) ∨
    Span base T pad (polygonKey base T pad v.val) (polygonKey base T pad u.val) := by
  rw [actual_blue] at h
  unfold BlueArc at h
  have hu := u.isLt
  have hv := v.isLt
  rcases h with h|h|h|h|h|⟨k,kt,eu,ev⟩
  all_goals try (unfold Span polygonKey; unfold cost maskStart at *; split_ifs <;> omega)
  · have h0 := port_bounds (pad:=pad) hb kt
    have keyu : polygonKey base T pad u.val=port base k := by simp [polygonKey,eu,h0.2]
    have keyv : polygonKey base T pad v.val=cost base T pad-1-maskEntry k := by
      unfold polygonKey
      rw [ev,if_neg (by omega),Nat.add_sub_cancel_left]
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k,kt,keyu,keyv⟩)))

theorem undirected_span (hb : 4≤base) {u v : Fin (cost base T pad)}
    (e : UndirEdge (graph base T pad) u v)
    (h : polygonKey base T pad u.val<polygonKey base T pad v.val) :
    Span base T pad (polygonKey base T pad u.val) (polygonKey base T pad v.val) := by
  unfold UndirEdge at e
  have either : Span base T pad (polygonKey base T pad u.val) (polygonKey base T pad v.val) ∨
      Span base T pad (polygonKey base T pad v.val) (polygonKey base T pad u.val) := by
    rcases e with r|b|r|b
    · exact red_span hb u v r
    · exact blue_span hb u v b
    · exact (red_span hb v u r).symm
    · exact (blue_span hb v u b).symm
  rcases either with h'|h'
  · exact h'
  · have o := span_order hb h'
    omega

theorem no_span_cross (hb : 4≤base) {a b c d : Nat}
    (h : Span base T pad a c) (g : Span base T pad b d)
    (a0 : 0<a ∨ c=1) (bound : d<cost base T pad)
    (ab : a<b) (bc : b<c) (cd : c<d) : False := by
  unfold Span at h g
  rcases h with h|h|h|⟨i,it,ha,hc⟩ <;> rcases g with g|g|g|⟨j,jt,hb',hd⟩
  all_goals try (simp only [cost,maskStart,port] at *; omega)
  · have ij : i<j := by unfold port at ha hb';omega
    have entry_mono : maskEntry i≤maskEntry j := by unfold maskEntry;split_ifs <;> omega
    omega

theorem root_incidence (hb : 4≤base) (v : Fin (cost base T pad))
    (e : UndirEdge (graph base T pad) root v) : v.val=1 := by
  unfold UndirEdge at e
  rcases e with e|e|e|e
  · rw [actual_red] at e
    unfold RedArc at e
    simp only [Fin.val_mk] at e
    unfold maskStart at e
    omega
  · rw [root_no_blue_out _ _ _ hb] at e
    contradiction
  · have f := root_no_in base T pad hb v true
    exact False.elim (by simpa [edge,e] using f)
  · have f := root_no_in base T pad hb v false
    exact False.elim (by simpa [edge,e] using f)

theorem polygon_certified (hb : 4≤base) : OuterPolygonCertified (graph base T pad) := by
  refine ⟨⟨fun v=>polygonKey base T pad v.val,key_inj,key_bound,?_⟩⟩
  intro u v x y e f h g j
  change polygonKey base T pad u.val<polygonKey base T pad v.val at h
  change polygonKey base T pad v.val<polygonKey base T pad x.val at g
  change polygonKey base T pad x.val<polygonKey base T pad y.val at j
  have sp1 := undirected_span hb e (by omega : polygonKey base T pad u.val<polygonKey base T pad x.val)
  have sp2 := undirected_span hb f (by omega : polygonKey base T pad v.val<polygonKey base T pad y.val)
  have a0 : 0<polygonKey base T pad u.val ∨ polygonKey base T pad x.val=1 := by
    by_cases z : polygonKey base T pad u.val=0
    · have r0 : polygonKey base T pad (root : Fin (cost base T pad)).val=0 := by unfold polygonKey maskStart; simp [root]
      have eu : u=root := key_inj (z.trans r0.symm)
      rw [eu] at e
      have ex := root_incidence hb x e
      exact Or.inr (by simp [polygonKey,ex,maskStart])
    · exact Or.inl (by omega)
  exact no_span_cross hb sp1 sp2 a0 (key_bound y) h g j

end ILR.G2Jan01.Strict.ClockMask

#print axioms ILR.G2Jan01.Strict.ClockMask.polygon_certified

