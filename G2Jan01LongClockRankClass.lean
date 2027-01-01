import G2Jan01LongClockCycles

namespace ILR.G2Jan01.LongClock
open ILR.G2W2SharedV22
open ILR.G2Jan01
variable {m : Nat} {S : Spec m} {d pad : Nat}

def Reach (G : Graph n) (u v : Fin n) : Prop :=
  ∃ x y : Nat, Walk G (single u) x y v
def cyclic (G : Graph n) (u : Fin n) : Prop :=
  ∃ x y : Nat, 0<x+y ∧ Walk G (single u) x y u
def RankOneScc (G : Graph n) (u : Fin n) : Prop :=
  cyclic G u ∧ ∀ v, Reach G u v → Reach G v u →
    ∀ x y a b : Nat, Walk G (single v) x y v →
      Walk G (single v) a b v → x*b=a*y

theorem reach_trans {G : Graph n} {u v w : Fin n} (a : Reach G u v) (b : Reach G v w) : Reach G u w := by
  obtain ⟨i,j,ha⟩ := a
  obtain ⟨x,y,hb⟩ := b
  obtain ⟨v',p,h0,tr,hr,hb⟩ := Walk.exists_trace hb
  have e : v'=v := by simpa [single] using h0
  subst v'
  exact ⟨_,_,tr.to_last_edge_walk ha⟩

theorem cyclic_level_mark {u : Fin (cost S d pad)} (h : cyclic (graph S d pad) u) :
    ∃ z : Fin (cost S d pad),Marked (decode z) ∧ level (decode u)=level (decode z) := by
  obtain ⟨x,y,pos,p⟩ := h
  obtain ⟨u',l,hit,tr,hr,hb⟩ := Walk.exists_trace p
  have eq : u'=u := by simpa [single] using hit
  subst u'
  have len := counts_length l
  have lpos : 0<l.length := by omega
  by_contra! no
  have avoid : ∀ z∈vertices l,¬Marked (decode z) := by
    intro z hz hm
    have lv := visited_level_between tr z (List.mem_cons_of_mem _ hz)
    exact no z hm (by omega)
  have bad := trace_earlier tr lpos avoid
  unfold Earlier at bad
  omega

theorem clock_forward (u : Fin (2*d)) (t : Nat) (h : u.val+t<2*d) :
    Reach (graph S d pad) (encode (Node.clock u)) (encode (Node.clock ⟨u.val+t,h⟩)) := by
  induction t with
  | zero =>
    refine ⟨0,0,.start ?_⟩
    simp [single]
  | succ t ih =>
    have h' : u.val+t<2*d := by omega
    let v : Fin (2*d) := ⟨u.val+t,h'⟩
    let w : Fin (2*d) := ⟨u.val+(t+1),h⟩
    obtain ⟨a,b,hp⟩ := ih h'
    by_cases red : v.val<d
    · refine ⟨a+1,b,.red hp ?_⟩
      apply (actual_red _ _).mpr
      simp [RedArc,v,w,red,Nat.add_assoc]
    · refine ⟨a,b+1,.blue hp ?_⟩
      apply (actual_blue _ _).mpr
      rw [decode_encode,decode_encode]
      change d≤v.val ∧ ((v.val+1<2*d ∧ w.val=v.val+1) ∨ (v.val+1=2*d ∧ w.val=0))
      exact ⟨by omega,Or.inl ⟨by dsimp [v] ; omega,by dsimp [v,w];omega⟩⟩

theorem clock_order_reach (u v : Fin (2*d)) (le : u.val≤v.val) :
    Reach (graph S d pad) (encode (Node.clock u)) (encode (Node.clock v)) := by
  have e : u.val+(v.val-u.val)=v.val := by omega
  have h : u.val+(v.val-u.val)<2*d := by rw [e]; exact v.isLt
  have hp := clock_forward (S:=S) (pad:=pad) u (v.val-u.val) h
  have eq : (⟨u.val+(v.val-u.val),h⟩ : Fin (2*d))=v := Fin.ext e
  simpa only [eq] using hp

theorem clock_reach_root (dp : 0<d) (u : Fin (2*d)) :
    Reach (graph S d pad) (encode (Node.clock u)) (encode (zeroClock dp)) := by
  let w : Fin (2*d) := ⟨2*d-1,by omega⟩
  obtain ⟨a,b,hp⟩ := clock_order_reach (S:=S) (pad:=pad) u w (by have := u.isLt;dsimp [w];omega)
  refine ⟨a,b+1,.blue hp ?_⟩
  apply (actual_blue _ _).mpr
  rw [decode_encode,decode_encode]
  change d≤w.val ∧ ((w.val+1<2*d ∧ (0:Nat)=w.val+1) ∨ (w.val+1=2*d ∧ (0:Nat)=0))
  exact ⟨by dsimp [w];omega,Or.inr ⟨by dsimp [w];omega,rfl⟩⟩

theorem clock_root_reach (dp : 0<d) (u : Fin (2*d)) :
    Reach (graph S d pad) (encode (zeroClock dp)) (encode (Node.clock u)) := by
  exact clock_order_reach (S:=S) (pad:=pad) ⟨0,by omega⟩ u (Nat.zero_le _)

theorem petal_mutual_root (k : Fin m) (w : Fin (sizePetal S k)) (sh : Shape S k) :
    Reach (graph S d pad) (encode (.petal k w)) (encode (.petal k (rootPetal k))) ∧
    Reach (graph S d pad) (encode (.petal k (rootPetal k))) (encode (.petal k w)) := by
  let v := G2W2ActualBouquetV21.decode w
  obtain ⟨x,y,hp,_⟩ := G2W2ActualBouquetV21.actual_suffix sh.b2 v
  have forward := lift_petal_walk (S:=S) (d:=d) (pad:=pad) k hp
  have back := lift_petal_walk (S:=S) (d:=d) (pad:=pad) k (G2W2ActualBouquetV21.terminal_prefix v)
  have e : G2W2ActualBouquetV21.encode v=w := G2W2ActualBouquetV21.encode_decode w
  rw [e] at forward back
  exact ⟨⟨x,y,forward⟩,⟨_,_,back⟩⟩

theorem rank_one_only_clock (sh : ∀ k,Shape S k) (u : Fin (cost S d pad))
    (h : RankOneScc (graph S d pad) u) : ∃ v : Fin (2*d),decode u=.clock v := by
  obtain ⟨z,hm,lv⟩ := cyclic_level_mark h.1
  cases ez : decode z <;> simp [ez,Marked] at hm
  case clock v =>
    rw [ez] at lv
    cases eu : decode u <;> simp [eu,level] at lv ⊢
  case petal k v =>
    rw [ez] at lv
    cases eu : decode u <;> simp [eu,level] at lv
    case clock => omega
    case target => omega
    case pre => omega
    case feed => omega
    case mask => have := k.isLt;omega
    case pad => have := k.isLt;omega
    case petal t w =>
      exfalso
      have e : u=encode (.petal t w) := by
        simpa only [encode_decode] using congrArg encode eu
      rw [e] at h
      have r := petal_mutual_root (S:=S) (d:=d) (pad:=pad) t w (sh t)
      have one := lift_petal_walk (d:=d) (pad:=pad) t (G2W2ActualBouquetV21.short_cycle (b:=S.b t) (r:=S.r t) (by have := (sh t).a2;omega))
      have two := lift_petal_walk (d:=d) (pad:=pad) t (G2W2ActualBouquetV21.long_cycle (a:=S.a t) (r:=S.r t) (sh t).b2)
      have equal := h.2 _ r.1 r.2 _ _ _ _ one two
      have q := (sh t).q_def
      have pos := (sh t).q_wide
      omega

theorem at_most_one_rank_one_scc (dp : 0<d) (sh : ∀ k,Shape S k) (u v : Fin (cost S d pad))
    (hu : RankOneScc (graph S d pad) u) (hv : RankOneScc (graph S d pad) v) :
    Reach (graph S d pad) u v ∧ Reach (graph S d pad) v u := by
  obtain ⟨a,ea⟩ := rank_one_only_clock sh u hu
  obtain ⟨b,eb⟩ := rank_one_only_clock sh v hv
  have eu : u=encode (.clock a) := by simpa only [encode_decode] using congrArg encode ea
  have ev : v=encode (.clock b) := by simpa only [encode_decode] using congrArg encode eb
  rw [eu,ev]
  exact ⟨reach_trans (clock_reach_root dp a) (clock_root_reach dp b),
    reach_trans (clock_reach_root dp b) (clock_root_reach dp a)⟩

end ILR.G2Jan01.LongClock

#print axioms ILR.G2Jan01.LongClock.cyclic_level_mark
#print axioms ILR.G2Jan01.LongClock.clock_reach_root
#print axioms ILR.G2Jan01.LongClock.petal_mutual_root
#print axioms ILR.G2Jan01.LongClock.rank_one_only_clock
#print axioms ILR.G2Jan01.LongClock.at_most_one_rank_one_scc

