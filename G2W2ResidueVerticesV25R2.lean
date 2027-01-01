import G2W2PathPhaseV23R1
import G2Gate

/-! Signed G2/W2 §2.1's two families of actual labels and §2.3's
surjectivity of pre-deletion feeder residues. The old interval-cover
arithmetic is instantiated only after exhibiting real long-circle
vertices with all b stated phases. -/
namespace ILR.G2W2SharedV22

open G2W2ActualBouquetV21 (Vertex encode decode_encode prefixR prefixB)
variable {m : Nat}

theorem raw_red_vertex (D : Spec m) (k : Fin m) (x : Nat) (hx : x≤D.a k) :
    ∃ v : Fin (sizePetal D k), raw D k v=-(x:Int) := by
  cases x with
  | zero =>
    refine ⟨encode (.root : Vertex (D.a k) (D.b k) (D.r k)),?_⟩
    simp [raw,prefixR,prefixB,decode_encode]
  | succ u =>
    let t : Fin (D.a k) := ⟨u,by omega⟩
    refine ⟨encode (.short t : Vertex (D.a k) (D.b k) (D.r k)),?_⟩
    simp [raw,prefixR,prefixB,decode_encode,t]

theorem raw_blue_vertex (D : Spec m) (k : Fin m) (_H : Shape D k)
    (t : Nat) (ht : t<D.b k) :
    ∃ v : Fin (sizePetal D k), raw D k v=(D.a k:Int)*(t:Int)-(D.r k:Int) := by
  let r := D.r k
  let b := D.b k
  change t<b at ht
  by_cases zero : r+t=0
  · have zr : r=0 := by omega
    have zt : t=0 := by omega
    refine ⟨encode (.root : Vertex (D.a k) b r),?_⟩
    change raw D k _=(D.a k:Int)*(t:Int)-(r:Int)
    simp [raw,prefixR,prefixB,decode_encode,zr,zt]
  · let u : Fin (r+b-1) := ⟨r+t-1,by omega⟩
    have v : u.val+1=r+t := by dsimp [u]; omega
    have er : min (u.val+1) r=r := Nat.min_eq_right (by omega)
    have eb : u.val+1-r=t := by omega
    refine ⟨encode (.long u : Vertex (D.a k) b r),?_⟩
    change raw D k _=(D.a k:Int)*(t:Int)-(r:Int)
    simp only [raw,decode_encode,prefixR,prefixB]
    change (D.a k:Int)*((u.val+1-r:Nat):Int)-((min (u.val+1) r:Nat):Int)=_
    rw [er,eb]

theorem all_raw_phases (D : Spec m) (k : Fin m) (H : Shape D k)
    (v : Fin (sizePetal D k)) :
    (∃ x : Nat, x≤D.a k ∧ raw D k v=-(x:Int)) ∨
    (∃ y : Nat, y<D.b k ∧ raw D k v=(D.a k:Int)*(y:Int)-(D.r k:Int)) := by
  let r := D.r k
  let b := D.b k
  cases dv : G2W2ActualBouquetV21.decode v with
  | root => exact .inl ⟨0,by omega,by simp [raw,dv,prefixR,prefixB]⟩
  | short z =>
    have hz := z.isLt
    exact .inl ⟨z.val+1,by omega,by simp [raw,dv,prefixR,prefixB]⟩
  | long z =>
    have hz : z.val<r+b-1 := z.isLt
    have rlt : r<D.a k := H.r_lt
    by_cases vr : z.val+1≤r
    · refine .inl ⟨z.val+1,by omega,?_⟩
      have e1 : min (z.val+1) r=z.val+1 := Nat.min_eq_left vr
      have e2 : z.val+1-r=0 := by omega
      unfold raw
      rw [dv]
      change (D.a k:Int)*((z.val+1-r:Nat):Int)-((min (z.val+1) r:Nat):Int)=_
      simp [e1,e2]
    · refine .inr ⟨z.val+1-r,by omega,?_⟩
      have e1 : min (z.val+1) r=r := Nat.min_eq_right (by omega)
      unfold raw
      rw [dv]
      change (D.a k:Int)*((z.val+1-r:Nat):Int)-((min (z.val+1) r:Nat):Int)=_
      rw [e1]

theorem xi_mod_raw (D : Spec m) (k : Fin m) (x : Fin D.A)
    (v : Fin (sizePetal D k)) :
    xi D k x v%(D.q k:Int)=((D.a k:Int)-1-(x.val:Int)-raw D k v)%(D.q k:Int) := by
  rw [xi,phi_raw,Int.sub_emod_emod]

theorem true_feeder_residue_cover (D : Spec m) (k : Fin m) (H : Shape D k) (z : Int) :
    ∃ (x : Fin D.A) (e : Fin (sizePetal D k)),
      x.val<D.a k ∧ xi D k x e%(D.q k:Int)=z%(D.q k:Int) := by
  let a : Int := D.a k
  let b : Int := D.b k
  let r : Int := D.r k
  let q : Int := D.q k
  have qa : q=a*b-r := H.detInt
  have a0 : 0<a := by have ha := H.a2; dsimp [a]; omega
  have q0 : 0<q := by have h := H.qpos; dsimp [q]; omega
  have r0 : 0≤r := by dsimp [r]; omega
  obtain ⟨u,t,l,u0,ua,t0,tb,eq⟩ := ILR.G2Gate.slotCover (s:=r-z)
    a0 q0 (show q≤a*b by omega)
  let xn := (a-1-u).toNat
  have ex : (xn:Int)=a-1-u := Int.toNat_of_nonneg (by omega)
  have xA : xn<D.a k := Int.ofNat_lt.mp (show (xn:Int)<a by omega)
  let x : Fin D.A := ⟨xn,Nat.lt_of_lt_of_le xA H.feed⟩
  obtain ⟨e,he⟩ := raw_blue_vertex D k H t.toNat (by dsimp [b] at tb; omega)
  change raw D k e=a*(t.toNat:Int)-r at he
  rw [Int.toNat_of_nonneg t0] at he
  refine ⟨x,e,xA,?_⟩
  rw [xi_mod_raw]
  change (a-1-(xn:Int)-raw D k e)%q=z%q
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  exact ⟨l,by rw [ex,he]; omega⟩

end ILR.G2W2SharedV22

#print axioms ILR.G2W2SharedV22.raw_red_vertex
#print axioms ILR.G2W2SharedV22.raw_blue_vertex
#print axioms ILR.G2W2SharedV22.all_raw_phases
#print axioms ILR.G2W2SharedV22.true_feeder_residue_cover
