import G2W2BouquetPaidV21R1

/-! The fixed offset path in signed G2/W2 §2.3 starts with the actual
remaining suffix of the entry circle. These paths are in the same
literal bouquet as the terminal prefixes and its two paid cycles. -/
namespace ILR.G2W2ActualBouquetV21

variable {a b r : Nat}

private theorem short_tail (d : Nat) (i : Fin a) (hd : i.val+1+d=a) :
    Trail (.short i : Vertex a b r) d 1 .root := by
  induction d generalizing i with
  | zero =>
    exact Trail.blue Trail.init (by exact (show i.val+1=a by omega))
  | succ d ih =>
    let next : Fin a := ⟨i.val+1,by omega⟩
    have H : next.val+1+d=a := by dsimp [next]; omega
    have step : Trail (.short i : Vertex a b r) 1 0 (.short next) :=
      Trail.red Trail.init (by rfl)
    have done := step.join (ih next H)
    have ed : 1+d=d+1 := Nat.add_comm _ _
    simpa only [ed,Nat.zero_add] using done

private theorem long_tail (d : Nat) (i : Fin (r+b-1))
    (hd : i.val+1+d=r+b-1) (hb : 2≤b) :
    Trail (.long i : Vertex a b r)
       (r-min (i.val+1) r) (b-(i.val+1-r)) .root := by
  induction d generalizing i with
  | zero =>
    have last : i.val+1=r+b-1 := by omega
    have mr : min (i.val+1) r=r := Nat.min_eq_right (by omega)
    have er : r-min (i.val+1) r=0 := by rw [mr]; omega
    have eb : b-(i.val+1-r)=1 := by omega
    rw [er,eb]
    exact Trail.blue Trail.init (by exact last)
  | succ d ih =>
    let next : Fin (r+b-1) := ⟨i.val+1,by omega⟩
    have H : next.val+1+d=r+b-1 := by dsimp [next]; omega
    have nxt : next.val+1=i.val+2 := rfl
    have tail := ih next H
    by_cases rstep : i.val+1<r
    · have step : Trail (.long i : Vertex a b r) 1 0 (.long next) :=
        Trail.red Trail.init (show RedArc (.long i : Vertex a b r) (.long next) from ⟨rstep,rfl⟩)
      have mr : min (i.val+1) r=i.val+1 := Nat.min_eq_left (by omega)
      have mn : min (next.val+1) r=next.val+1 := Nat.min_eq_left (by omega)
      have er : 1+(r-min (next.val+1) r)=r-min (i.val+1) r := by rw [mr,mn]; omega
      have eb : 0+(b-(next.val+1-r))=b-(i.val+1-r) := by omega
      simpa only [er,eb] using step.join tail
    · have step : Trail (.long i : Vertex a b r) 0 1 (.long next) :=
        Trail.blue Trail.init (show BlueArc (.long i : Vertex a b r) (.long next) from ⟨by omega,rfl⟩)
      have mr : min (i.val+1) r=r := Nat.min_eq_right (by omega)
      have mn : min (next.val+1) r=r := Nat.min_eq_right (by omega)
      have er : 0+(r-min (next.val+1) r)=r-min (i.val+1) r := by rw [mr,mn]; omega
      have eb : 1+(b-(next.val+1-r))=b-(i.val+1-r) := by omega
      simpa only [er,eb] using step.join tail

theorem actual_suffix (hb : 2≤b) (v : Vertex a b r) :
    ∃ x y, Trail v x y .root ∧
      match v with
      | .root => x=0 ∧ y=0
      | .short _ => x+prefixR v=a ∧ y+prefixB v=1
      | .long _ => x+prefixR v=r ∧ y+prefixB v=b := by
  cases v with
  | root => exact ⟨0,0,.init,rfl,rfl⟩
  | short i =>
    have hi := i.isLt
    exact ⟨a-(i.val+1),1,short_tail _ i (by omega),by simp [prefixR]; omega,by simp [prefixB]⟩
  | long i =>
    have hi := i.isLt
    have hp : min (i.val+1) r≤r := Nat.min_le_right _ _
    exact ⟨r-min (i.val+1) r,b-(i.val+1-r),long_tail (r+b-1-(i.val+1)) i (by omega) hb,
      by simp only [prefixR]; omega,by simp only [prefixB]; omega⟩

theorem prefix_bounded (hr : r≤a) (hb : 2≤b) (v : Vertex a b r) :
    prefixR v≤a ∧ prefixB v≤b := by
  cases v with
  | root => simp [prefixR,prefixB]
  | short i =>
    have hi := i.isLt
    simp only [prefixR,prefixB]
    omega
  | long i =>
    have hi := i.isLt
    have hp : min (i.val+1) r≤r := Nat.min_le_right _ _
    simp only [prefixR,prefixB]
    omega

end ILR.G2W2ActualBouquetV21

#print axioms ILR.G2W2ActualBouquetV21.actual_suffix
#print axioms ILR.G2W2ActualBouquetV21.prefix_bounded
