import G2W2BouquetCountsV21R1

/-! W2 §2.1: the sufficient direction uses genuinely traversed whole
circles followed by the actual terminal prefix in the same graph.
Zero red length in the long circle is allowed. -/
namespace ILR.G2W2ActualBouquetV21

variable {a b r : Nat}

private theorem short_prefix (a b r t : Nat) (ht : t<a) :
    Trail (.root : Vertex a b r) (t+1) 0 (.short ⟨t,ht⟩) := by
  induction t with
  | zero => exact Trail.red Trail.init (by rfl)
  | succ t ih => exact Trail.red (ih (by omega)) (by rfl)

private theorem long_prefix (a b r t : Nat) (ht : t<r+b-1) :
    Trail (.root : Vertex a b r) (min (t+1) r) (t+1-r) (.long ⟨t,ht⟩) := by
  induction t with
  | zero =>
    by_cases er : r=0
    · have s : Trail (.root : Vertex a b r) 0 1 (.long ⟨0,ht⟩) :=
        Trail.blue Trail.init (show BlueArc .root (.long ⟨0,ht⟩ : Vertex a b r) from ⟨er,rfl⟩)
      simpa [er] using s
    · have hr : 0<r := by omega
      have s : Trail (.root : Vertex a b r) 1 0 (.long ⟨0,ht⟩) :=
        Trail.red Trail.init (show RedArc .root (.long ⟨0,ht⟩ : Vertex a b r) from ⟨hr,rfl⟩)
      have h1 : min (0+1) r=1 := Nat.min_eq_left (by omega)
      have h2 : 0+1-r=0 := by omega
      simpa only [h1,h2] using s
  | succ t ih =>
    have hp : t<r+b-1 := by omega
    by_cases isR : t+1<r
    · have seg : Trail (.root : Vertex a b r) (min (t+1) r+1) (t+1-r) (.long ⟨t+1,ht⟩) :=
        Trail.red (ih hp) (by exact ⟨isR,rfl⟩)
      have h1 : min (t+2) r=min (t+1) r+1 := by
        rw [Nat.min_eq_left (show t+2≤r by omega),Nat.min_eq_left (show t+1≤r by omega)]
      have h2 : t+2-r=t+1-r := by omega
      change Trail (.root : Vertex a b r) (min (t+2) r) (t+2-r) (.long ⟨t+1,ht⟩)
      rwa [h1,h2]
    · have seg : Trail (.root : Vertex a b r) (min (t+1) r) (t+1-r+1) (.long ⟨t+1,ht⟩) :=
        Trail.blue (ih hp) (show BlueArc (.long ⟨t,hp⟩ : Vertex a b r) (.long ⟨t+1,ht⟩) from by
          change r≤t+1 ∧ t+1=t+1
          exact ⟨by omega,rfl⟩)
      have h1 : min (t+2) r=min (t+1) r := by
        rw [Nat.min_eq_right (show r≤t+2 by omega),Nat.min_eq_right (show r≤t+1 by omega)]
      have h2 : t+2-r=t+1-r+1 := by omega
      change Trail (.root : Vertex a b r) (min (t+2) r) (t+2-r) (.long ⟨t+1,ht⟩)
      rwa [h1,h2]

theorem terminal_prefix (v : Vertex a b r) : Trail .root (prefixR v) (prefixB v) v := by
  cases v with
  | root => exact .init
  | short i => exact short_prefix a b r i.val i.isLt
  | long i => exact long_prefix a b r i.val i.isLt

theorem short_cycle (positive : 0<a) : Trail (.root : Vertex a b r) a 1 .root := by
  have h : a-1<a := by omega
  have e : a-1+1=a := by omega
  have s := Trail.blue (v:=.short ⟨a-1,h⟩) (u:=.root) (short_prefix a b r (a-1) h)
    (show BlueArc (.short ⟨a-1,h⟩ : Vertex a b r) .root from e)
  simpa only [e,Nat.zero_add] using s

theorem long_cycle (big : 2≤b) : Trail (.root : Vertex a b r) r b .root := by
  have h : r+b-2<r+b-1 := by omega
  have e : r+b-2+1=r+b-1 := by omega
  have s := Trail.blue (v:=.long ⟨r+b-2,h⟩) (u:=.root) (long_prefix a b r (r+b-2) h)
    (show BlueArc (.long ⟨r+b-2,h⟩ : Vertex a b r) .root from e)
  have i : min (r+b-2+1) r=r := Nat.min_eq_right (by omega)
  have j : r+b-2+1-r+1=b := by omega
  simpa only [i,j] using s

private theorem short_pumps (positive : 0<a) (k : Nat) : Trail (.root : Vertex a b r) (k*a) k .root := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    exact .init
  | succ k ih => simpa only [Nat.succ_mul] using ih.join (short_cycle positive)

private theorem long_pumps (big : 2≤b) (l : Nat) : Trail (.root : Vertex a b r) (l*r) (l*b) .root := by
  induction l with
  | zero =>
    simp only [Nat.zero_mul]
    exact .init
  | succ l ih => simpa only [Nat.succ_mul] using ih.join (long_cycle big)

theorem written_trail (positive : 0<a) (big : 2≤b) {v : Vertex a b r} {i j : Nat}
    (f : Written v i j) : Trail .root i j v := by
  obtain ⟨k,l,rfl,rfl⟩ := f
  exact ((short_pumps positive k).join (long_pumps big l)).join (terminal_prefix v)

theorem real_terminal_exact (positive : 0<a) (big : 2≤b) (v : Vertex a b r) (i j : Nat) :
    reachSet (graph a b r) i j (single (encode (.root : Vertex a b r))) (encode v)=true ↔
      Written v i j := by
  rw [reachSet_iff_walk,real_path_exact]
  exact ⟨trail_counts big,written_trail positive big⟩

theorem real_root_exact (positive : 0<a) (big : 2≤b) (i j : Nat) :
    reachSet (graph a b r) i j (single (encode (.root : Vertex a b r)))
      (encode (.root : Vertex a b r))=true ↔ ∃ k l, i=k*a+l*r ∧ j=k+l*b := by
  rw [real_terminal_exact positive big]
  simp [Written,prefixR,prefixB]

end ILR.G2W2ActualBouquetV21

#print axioms ILR.G2W2ActualBouquetV21.terminal_prefix
#print axioms ILR.G2W2ActualBouquetV21.short_cycle
#print axioms ILR.G2W2ActualBouquetV21.long_cycle
#print axioms ILR.G2W2ActualBouquetV21.real_terminal_exact
#print axioms ILR.G2W2ActualBouquetV21.real_root_exact
