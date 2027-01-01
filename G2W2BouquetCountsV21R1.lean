import G2W2ActualBouquetV21R1

/-! Converse counting from the real W2 bouquet. Every genuine walk
starting at the common root consists, in Parikh counts, of completed
copies of its two literal circles plus the actual terminal prefix. -/
namespace ILR.G2W2ActualBouquetV21

variable {a b r : Nat}

def prefixR : Vertex a b r→Nat
  | .root => 0
  | .short i => i.val+1
  | .long i => min (i.val+1) r

def prefixB : Vertex a b r→Nat
  | .root => 0
  | .short _ => 0
  | .long i => i.val+1-r

theorem red_prefix {u v : Vertex a b r} (h : RedArc u v) :
    prefixR u+1=prefixR v ∧ prefixB u=prefixB v := by
  cases u with
  | root =>
    cases v with
    | root => exact h.elim
    | short i =>
      simp only [RedArc] at h
      simp [prefixR,prefixB,h]
    | long i =>
      obtain ⟨hr,hi⟩ := h
      simp only [prefixR,prefixB,hi,Nat.zero_add]
      rw [Nat.min_eq_left (by omega)]
      omega
  | short i =>
    cases v with
    | root => exact h.elim
    | short j =>
      simp only [RedArc] at h
      simp [prefixR,prefixB,h]
    | long j => exact h.elim
  | long i =>
    cases v with
    | root => exact h.elim
    | short j => exact h.elim
    | long j =>
      obtain ⟨lt,eq⟩ := h
      simp only [prefixR,prefixB,eq]
      rw [Nat.min_eq_left (show i.val+1≤r by omega),Nat.min_eq_left (show i.val+1+1≤r by omega)]
      omega

theorem blue_prefix (big : 2≤b) {u v : Vertex a b r} (h : BlueArc u v) :
    ∃ k l : Nat, prefixR u=k*a+l*r+prefixR v ∧ prefixB u+1=k+l*b+prefixB v := by
  cases u with
  | root =>
    cases v with
    | root => exact h.elim
    | short i => exact h.elim
    | long i =>
      obtain ⟨r0,i0⟩ := h
      refine ⟨0,0,?_⟩
      simp [prefixR,prefixB,r0,i0]
  | short i =>
    cases v with
    | root =>
      have e : i.val+1=a := h
      exact ⟨1,0,by simp [prefixR,prefixB,e]⟩
    | short j => exact h.elim
    | long j => exact h.elim
  | long i =>
    cases v with
    | root =>
      have e : i.val+1=r+b-1 := h
      refine ⟨0,1,?_⟩
      simp only [prefixR,prefixB,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero]
      rw [Nat.min_eq_right (show r≤i.val+1 by omega)]
      omega
    | short j => exact h.elim
    | long j =>
      obtain ⟨le,e⟩ := h
      refine ⟨0,0,?_⟩
      simp only [prefixR,prefixB,e,Nat.zero_mul,Nat.zero_add]
      rw [Nat.min_eq_right le,Nat.min_eq_right (show r≤i.val+1+1 by omega)]
      omega

def Written (v : Vertex a b r) (i j : Nat) : Prop :=
  ∃ k l : Nat, i=k*a+l*r+prefixR v ∧ j=k+l*b+prefixB v

theorem trail_counts (big : 2≤b) {v : Vertex a b r} {i j : Nat}
    (p : Trail .root i j v) : Written v i j := by
  induction p with
  | init => exact ⟨0,0,by simp [prefixR,prefixB]⟩
  | red _ h ih =>
    obtain ⟨k,l,hi,hj⟩ := ih
    obtain ⟨x,y⟩ := red_prefix h
    exact ⟨k,l,by omega,by omega⟩
  | blue _ h ih =>
    obtain ⟨k,l,hi,hj⟩ := ih
    obtain ⟨d,e,x,y⟩ := blue_prefix big h
    refine ⟨k+d,l+e,?_,?_⟩
    · simp only [Nat.add_mul]
      omega
    · simp only [Nat.add_mul]
      omega

theorem real_counts (big : 2≤b) {v : Vertex a b r} {i j : Nat}
    (p : Walk (graph a b r) (single (encode (.root : Vertex a b r))) i j (encode v)) :
    Written v i j :=
  trail_counts big ((real_path_exact _ _ _ _).mp p)

end ILR.G2W2ActualBouquetV21

#print axioms ILR.G2W2ActualBouquetV21.red_prefix
#print axioms ILR.G2W2ActualBouquetV21.blue_prefix
#print axioms ILR.G2W2ActualBouquetV21.real_counts
