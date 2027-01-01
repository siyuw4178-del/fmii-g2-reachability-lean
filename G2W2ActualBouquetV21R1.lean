import ILR.GraphLemmas

/-! The actual isolated G2/W2 §2.1 bouquet: R^a B and R^r B^b,
with precisely one common real vertex. No rank or residue labels are
substituted for its edges; they will be computed from these edges. -/
namespace ILR.G2W2ActualBouquetV21

variable {a b r : Nat}

def cost (a b r : Nat) : Nat := 1+a+(r+b-1)

inductive Vertex (a b r : Nat) where
  | root
  | short (i : Fin a)
  | long (i : Fin (r+b-1))

def encode : Vertex a b r → Fin (cost a b r)
  | .root => ⟨0,by unfold cost; omega⟩
  | .short i => ⟨i.val+1,by have h := i.isLt; unfold cost; omega⟩
  | .long i => ⟨1+a+i.val,by have h := i.isLt; unfold cost; omega⟩

def decode (v : Fin (cost a b r)) : Vertex a b r :=
  if e : v.val=0 then .root
  else if l : v.val≤a then .short ⟨v.val-1,by omega⟩
  else .long ⟨v.val-(1+a),by have h := v.isLt; unfold cost at h; omega⟩

theorem decode_encode (v : Vertex a b r) : decode (encode v)=v := by
  cases v with
  | root => rfl
  | short i =>
    have hi := i.isLt
    simp only [encode,decode]
    rw [dif_neg (show i.val+1≠0 by omega),dif_pos (show i.val+1≤a by omega)]
    apply congrArg Vertex.short
    apply Fin.ext
    change i.val+1-1=i.val
    omega
  | long i =>
    simp only [encode,decode]
    rw [dif_neg (show 1+a+i.val≠0 by omega),dif_neg (show ¬1+a+i.val≤a by omega)]
    apply congrArg Vertex.long
    apply Fin.ext
    change 1+a+i.val-(1+a)=i.val
    omega

theorem encode_decode (v : Fin (cost a b r)) : encode (decode v)=v := by
  apply Fin.ext
  by_cases e : v.val=0
  · simp [decode,e,encode]
  · by_cases f : v.val≤a
    · simp only [decode,dif_neg e,dif_pos f,encode]
      omega
    · simp only [decode,dif_neg e,dif_neg f,encode]
      omega

theorem exact_vertex_cost (a b r : Nat) (bp : 0<b) : cost a b r=a+b+r := by
  unfold cost
  omega

def RedArc : Vertex a b r→Vertex a b r→Prop
  | .root,.short i => i.val=0
  | .short i,.short j => j.val=i.val+1
  | .root,.long i => 0<r ∧ i.val=0
  | .long i,.long j => i.val+1<r ∧ j.val=i.val+1
  | _,_ => False

def BlueArc : Vertex a b r→Vertex a b r→Prop
  | .short i,.root => i.val+1=a
  | .root,.long i => r=0 ∧ i.val=0
  | .long i,.long j => r≤i.val+1 ∧ j.val=i.val+1
  | .long i,.root => i.val+1=r+b-1
  | _,_ => False

noncomputable def graph (a b r : Nat) : Graph (cost a b r) := by
  classical
  exact ⟨fun u v => decide (RedArc (decode u) (decode v)),
    fun u v => decide (BlueArc (decode u) (decode v))⟩

theorem actual_red (u v : Vertex a b r) :
    (graph a b r).red (encode u) (encode v)=true ↔ RedArc u v := by
  simp [graph,decode_encode]

theorem actual_blue (u v : Vertex a b r) :
    (graph a b r).blue (encode u) (encode v)=true ↔ BlueArc u v := by
  simp [graph,decode_encode]

inductive Trail (s : Vertex a b r) : Nat→Nat→Vertex a b r→Prop
  | init : Trail s 0 0 s
  | red {i j v u} : Trail s i j v → RedArc v u → Trail s (i+1) j u
  | blue {i j v u} : Trail s i j v → BlueArc v u → Trail s i (j+1) u

theorem Trail.join {s u v : Vertex a b r} {i j x y : Nat}
    (first : Trail s i j u) (tail : Trail u x y v) : Trail s (i+x) (j+y) v := by
  induction tail with
  | init => simpa only [Nat.add_zero] using first
  | red _ e ih => rw [←Nat.add_assoc]; exact ih.red e
  | blue _ e ih => rw [←Nat.add_assoc]; exact ih.blue e

theorem to_real {s v : Vertex a b r} {i j : Nat} (h : Trail s i j v) :
    Walk (graph a b r) (single (encode s)) i j (encode v) := by
  induction h with
  | init => exact .start (by simp [single])
  | red _ e ih => exact .red ih ((actual_red _ _).mpr e)
  | blue _ e ih => exact .blue ih ((actual_blue _ _).mpr e)

theorem from_real {s : Vertex a b r} {v : Fin (cost a b r)} {i j : Nat}
    (h : Walk (graph a b r) (single (encode s)) i j v) : Trail s i j (decode v) := by
  induction h with
  | @start v yes =>
    have e : v=encode s := by simpa [single] using yes
    rw [e,decode_encode]
    exact .init
  | red _ e ih => exact .red ih (by simpa [graph] using e)
  | blue _ e ih => exact .blue ih (by simpa [graph] using e)

theorem real_path_exact (s v : Vertex a b r) (i j : Nat) :
    Walk (graph a b r) (single (encode s)) i j (encode v) ↔ Trail s i j v :=
  ⟨fun h => by simpa only [decode_encode] using from_real h,to_real⟩

end ILR.G2W2ActualBouquetV21

#print axioms ILR.G2W2ActualBouquetV21.exact_vertex_cost
#print axioms ILR.G2W2ActualBouquetV21.encode_decode
#print axioms ILR.G2W2ActualBouquetV21.decode_encode
#print axioms ILR.G2W2ActualBouquetV21.real_path_exact
