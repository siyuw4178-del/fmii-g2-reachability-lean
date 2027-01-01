import G2Jan01StrictLongCentralPad

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m k : Nat} {G : Graph (cost d X+m)}

/-- No old singleton is lost when the exact paid pure-red tail is appended:
all new vertices have y=d+1 and x>X, while even nonisolated old support
is absent at all such coordinates. -/
theorem all_old_points_survive (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (pos : 0<k) {v : Fin (cost d X+m)} (x y : Nat)
    (iso : IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) v) :
    IsPoint (inputSet (padded G pos) (padInputs d X m k 0) (x+1) y) (v.castAdd k) := by
  apply old_point_survives hd fit C pos x y _ iso
  by_cases close : x≤X
  · exact Or.inl close
  · right
    intro eq
    subst y
    exact (beyond_last_no_hit hd fit C A x (by omega) v ((full_input x (d+1) v).mp iso.hit))

theorem padded_lr (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (pos : 0<k) (old : ∀ v : Fin (cost d X+m),∃ x y,IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) v) :
    LocallyReachable (padded G pos) (padInputs d X m k) := by
  classical
  have all : ∀ v : Fin (cost d X+m+k),∃ x y,IsPoint
      (inputSet (padded G pos) (padInputs d X m k 0) (x+1) y) v := by
    intro v
    rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
    · obtain ⟨x,y,iso⟩ := old v
      exact ⟨x,y,all_old_points_survive hd fit C A pos x y iso⟩
    · exact ⟨X+1+v.val,d+1,tail_point hd fit C A pos v⟩
  choose x y h using all
  let N := 1+Finset.univ.sup (fun v : Fin (cost d X+m+k)=>x v+1+y v)
  refine ⟨N,⟨by dsimp [N];omega,?_⟩⟩
  intro v
  have le : x v+1+y v≤N := by
    have h : x v+1+y v≤Finset.univ.sup (fun w : Fin (cost d X+m+k)=>x w+1+y w) :=
      Finset.le_sup (f:=fun w=>x w+1+y w) (Finset.mem_univ v)
    dsimp [N]
    omega
  exact ⟨0,⟨x v+1,by omega⟩,⟨y v,by omega⟩,by change 0<x v+1+y v;omega,
    by change x v+1+y v≤N;omega,h v⟩

theorem padded_lri_lower (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) {P : Nat}
    (pp : 0<P) (res : BranchResidues G P) (pos : 0<k) (N : Nat) :
    IsReachableIn (padded G pos) (padInputs d X m k) N → 2 * (d+1+d*P)≤N := by
  intro lr
  obtain ⟨i,x,y,_,le,iso⟩ := lr.2 (targetFull.castAdd k)
  have e : i=0 := Fin.ext (by have := i.isLt;omega)
  subst i
  exact ((padded_target_first hd fit C pp res pos).2 _ _ iso).trans le

theorem old_address_red_free (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G) :
    ∀ v,edge G true oldAddress v=false := by
  intro v
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [C.left true (lastAddress d X) v]
    apply Bool.eq_false_iff.mpr
    intro h
    have e := (actual_red (lastAddress d X) v).mp h
    have hv := v.isLt
    unfold R cost at *
    change _ at e
    simp only [Fin.val_mk] at e
    rcases e with e|e|e|e|e|e <;> omega
  · apply Bool.eq_false_iff.mpr
    intro h
    exact Bool.noConfusion (A true (lastAddress d X) v h).2

theorem old_address_notBoth (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) :
    NotBothIn G oldAddress := by
  intro u v ⟨e,f⟩
  rcases fin_join_cases u with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · have h := address_notBothIn hd (lastAddress d X) (by change 6*d+6≤5*d+4+X;omega)
    exact h u v ⟨(C.left true u _).symm.trans e,(C.left false v _).symm.trans f⟩
  · rw [C.noReturn false v _] at f
    contradiction
  · rw [C.noReturn true u _] at e
    contradiction
  · rw [C.noReturn true u _] at e
    contradiction

theorem tail_no_in (pos : 0<k) (c : Bool) (u : Fin k) : edge (redTail k) c u (tailRoot pos)=false := by
  cases c
  · rfl
  · simp [redTail,edge]

theorem tail_restrained (k : Nat) : Restrained (redTail k) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v w h e
    apply Fin.ext
    simp [redTail] at h e
    omega
  · intro v u w h e
    apply Fin.ext
    simp [redTail] at h e
    omega
  · intro u v w h e;contradiction
  · intro v u w h e;contradiction
  · intro v iR iB oR oB h e;contradiction

def tailFan (k : Nat) : FanPath (redTail k) where
  key := Fin.val
  inj := fun _ _ h=>Fin.ext h
  bound := Fin.isLt
  edge := by
    intro u v h
    simp [UndirEdge,redTail] at h
    omega

theorem tail_polygon (k : Nat) : OuterPolygonCertified (redTail k) := by
  refine ⟨⟨Fin.val,fun _ _ h=>Fin.ext h,Fin.isLt,?_⟩⟩
  intro u v x y h e a b c
  simp [UndirEdge,redTail] at h e
  omega

theorem tail_width (pos : 0<k) : WidthTwoCertified (redTail k) :=
  ⟨fanCertificate (tailFan k) pos,fan_vertex_cover _,fan_edge_cover _⟩

theorem padded_structure (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (pos : 0<k) (r : Restrained G) (p : OuterPolygonCertified G) (w : WidthTwoCertified G) :
    Restrained (padded G pos) ∧ OuterPolygonCertified (padded G pos) ∧ WidthTwoCertified (padded G pos) :=
  ⟨spare_bridge_restrained r (tail_restrained k) (old_address_red_free hd fit C A)
      (old_address_notBoth hd fit C) (tail_no_in pos),
    bridge_outer_polygon p (tail_polygon k) oldAddress _ true,
    bridge_width_two w (tail_width pos)⟩

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.all_old_points_survive
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_lr
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_lri_lower
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_structure

