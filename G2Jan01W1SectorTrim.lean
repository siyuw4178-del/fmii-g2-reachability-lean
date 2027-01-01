import G2Jan01W1Adjacent

namespace ILR.G2Jan01.W1
open Fiber
variable {n : Nat} {G : Graph n}

theorem trim_scaled_safe (A D e H : Int) (a0 : 0≤A) (d0 : 0<D)
    (e0 : 0<e) (h0 : 0≤H) :
    ∃ k : Int,0≤k ∧ 0≤A-k*(e*D) ∧ A-k*(e*D)<(H+e)*D ∧
      (k=0∨H*D≤A-k*(e*D)) := by
  by_cases h : H*D≤A
  · obtain ⟨k,k0,lo,hi⟩ := trim_scaled A D e H d0 e0 h
    exact ⟨k,k0,(Int.mul_nonneg h0 d0.le).trans lo,hi,Or.inr lo⟩
  · refine ⟨0,by simp,by simp [a0],?_,Or.inl rfl⟩
    rw [Int.zero_mul,Int.sub_zero,Int.add_mul]
    have p := Int.mul_pos e0 d0
    omega

/-- Signed margin under two true basis trims. Either a changed term
still pays H·D, or every changed term has zero contribution, in which
case the exact old signed height stays unchanged. -/
theorem scaled_margin_preserved (D H M A B A' B' c e old new : Int)
    (d0 : 0<D) (hm : M<H)
    (a0 : 0≤A') (b0 : 0≤B') (c0 : 0≤c) (e0 : 0≤e)
    (eqOld : D*old=A*c+B*e) (eqNew : D*new=A'*c+B'*e)
    (ta : A'=A∨H*D≤A') (tb : B'=B∨H*D≤B') (oldBig : M<old) :
    M<new := by
  by_cases left : A'≠A ∧ 0<c
  · have lo : H*D≤A' := ta.resolve_left left.1
    have c1 := Int.mul_le_mul_of_nonneg_left (show 1≤c by omega) a0
    rw [Int.mul_one] at c1
    have right := Int.mul_nonneg b0 e0
    have p : D*M<D*H := Int.mul_lt_mul_of_pos_left hm d0
    have ee : D*H=H*D := Int.mul_comm _ _
    rw [ee] at p
    have g : D*M<D*new := by omega
    exact Int.lt_of_mul_lt_mul_left g d0.le
  · by_cases right : B'≠B ∧ 0<e
    · have lo : H*D≤B' := tb.resolve_left right.1
      have e1 := Int.mul_le_mul_of_nonneg_left (show 1≤e by omega) b0
      rw [Int.mul_one] at e1
      have zero := Int.mul_nonneg a0 c0
      have p : D*M<D*H := Int.mul_lt_mul_of_pos_left hm d0
      have ee : D*H=H*D := Int.mul_comm _ _
      rw [ee] at p
      have g : D*M<D*new := by omega
      exact Int.lt_of_mul_lt_mul_left g d0.le
    · have aa : A'*c=A*c := by
        by_cases h : A'=A
        · rw [h]
        · have z : c=0 := by by_contra e; exact left ⟨h,by omega⟩
          simp [z]
      have bb : B'*e=B*e := by
        by_cases h : B'=B
        · rw [h]
        · have z : e=0 := by by_contra h'; exact right ⟨h,by omega⟩
          simp [z]
      have eq : D*new=D*old := by omega
      have eq' := Int.eq_of_mul_eq_mul_left d0.ne' eq
      omega

def sectorThreshold (n M : Nat) := M+n+1

/-- Zero-narrow true adjacent sector compression. The two original
integer directional multipliers are paid once, all coordinates remain
nonnegative integers, and every original extreme guard is preserved.
The additive term is 2n(M+n+1), not an inflated n face-threshold. -/
theorem no_narrow_sector_trim {u v p : Fiber.G} {M : Nat}
    (ua : ActualDirection G u) (va : ActualDirection G v)
    (up : 0<detN u p) (vp : 0<detN p v) (uv : 0<detN u v)
    (adj : ∀ r,ActualDirection G r →
      (0≤detN r u∧0≤detN r v∧(M:Int)<detN r p) ∨
      (detN r u≤0∧detN r v≤0∧detN r p< -(M:Int)))
    (pLong : n<dirLen p) :
    ∃ q : Fiber.G, q.1≤p.1 ∧ q.2≤p.2 ∧ n<dirLen q ∧
      dirLen q≤2*n*sectorThreshold n M+Period G u+Period G v ∧
      Guard G M p q ∧ NoNarrow G M q ∧
      CommonShift G (minus (inc q) (inc p)) := by
  let D := detN u v
  let a := detN p v
  let b := detN u p
  let tu := directionBank (canonicalBank G u)
  let tv := directionBank (canonicalBank G v)
  let H := sectorThreshold n M
  have hu : 0<(tu:Int) := Int.ofNat_lt.mpr (directionBank_positive G u ua.1)
  have hv : 0<(tv:Int) := Int.ofNat_lt.mpr (directionBank_positive G v va.1)
  have hH : (0:Int)≤H := by omega
  have hm : (M:Int)<H := by unfold H sectorThreshold; omega
  obtain ⟨i,i0,a0,ab,ta⟩ := trim_scaled_safe a D tu H vp.le uv hu hH
  obtain ⟨j,j0,b0,bb,tb⟩ := trim_scaled_safe b D tv H up.le uv hv hH
  let a' := a-i*((tu:Int)*D)
  let b' := b-j*((tv:Int)*D)
  change 0≤a' at a0
  change 0≤b' at b0
  change a'<(H+tu)*D at ab
  change b'<(H+tv)*D at bb
  change i=0∨(H:Int)*D≤a' at ta
  change j=0∨(H:Int)*D≤b' at tb
  change 0<D at uv
  let w := minus (minus (inc p) (scale (i*(tu:Int)) (inc u))) (scale (j*(tv:Int)) (inc v))
  have scaledP : scale D (inc p)=plus (scale a (inc u)) (scale b (inc v)) := cramer_identity _ _ _
  have scaledW : scale D w=plus (scale a' (inc u)) (scale b' (inc v)) := by
    have p1 := congrArg Prod.fst scaledP
    have p2 := congrArg Prod.snd scaledP
    simp only [scale,plus] at p1 p2
    unfold w a' b'
    ext <;> simp only [scale,minus,plus,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> omega
  have nn1 : 0≤w.1 := by
    have e := congrArg Prod.fst scaledW
    change D*w.1=a'*(u.1:Int)+b'*(v.1:Int) at e
    have rhs := Int.add_nonneg (Int.mul_nonneg a0 (Int.ofNat_nonneg u.1)) (Int.mul_nonneg b0 (Int.ofNat_nonneg v.1))
    by_cases h : 0≤w.1
    · exact h
    · exact False.elim ((not_lt_of_ge (show 0≤D*w.1 by omega)) (Int.mul_neg_of_pos_of_neg uv (lt_of_not_ge h)))
  have nn2 : 0≤w.2 := by
    have e := congrArg Prod.snd scaledW
    change D*w.2=a'*(u.2:Int)+b'*(v.2:Int) at e
    have rhs := Int.add_nonneg (Int.mul_nonneg a0 (Int.ofNat_nonneg u.2)) (Int.mul_nonneg b0 (Int.ofNat_nonneg v.2))
    by_cases h : 0≤w.2
    · exact h
    · exact False.elim ((not_lt_of_ge (show 0≤D*w.2 by omega)) (Int.mul_neg_of_pos_of_neg uv (lt_of_not_ge h)))
  let q : Fiber.G := (w.1.toNat,w.2.toNat)
  have eq : inc q=w := Prod.ext (Int.toNat_of_nonneg nn1) (Int.toNat_of_nonneg nn2)
  have scaledQ := scaledW
  rw [←eq] at scaledQ
  have qEq : D*(dirLen q:Int)=a'*(dirLen u:Int)+b'*(dirLen v:Int) := by
    have e1 := congrArg Prod.fst scaledQ
    have e2 := congrArg Prod.snd scaledQ
    simp only [scale,plus,inc] at e1 e2
    simp only [dirLen,Int.ofNat_add,Int.mul_add]
    omega
  have ua0 : 0<(dirLen u:Int) := Int.ofNat_lt.mpr (dirLen_pos ua.1)
  have va0 : 0<(dirLen v:Int) := Int.ofNat_lt.mpr (dirLen_pos va.1)
  have q1 : q.1≤p.1 := by
    have e := congrArg Prod.fst eq
    simp only [inc,w,minus,scale] at e
    have mi := Int.mul_nonneg (Int.mul_nonneg i0 hu.le) (Int.ofNat_nonneg u.1)
    have mj := Int.mul_nonneg (Int.mul_nonneg j0 hv.le) (Int.ofNat_nonneg v.1)
    omega
  have q2 : q.2≤p.2 := by
    have e := congrArg Prod.snd eq
    simp only [inc,w,minus,scale] at e
    have mi := Int.mul_nonneg (Int.mul_nonneg i0 hu.le) (Int.ofNat_nonneg u.2)
    have mj := Int.mul_nonneg (Int.mul_nonneg j0 hv.le) (Int.ofNat_nonneg v.2)
    omega
  have keepA : a'=a∨(H:Int)*D≤a' := by
    rcases ta with z|h
    · left; simp [a',z]
    · exact Or.inr h
  have keepB : b'=b∨(H:Int)*D≤b' := by
    rcases tb with z|h
    · left; simp [b',z]
    · exact Or.inr h
  have qLong : n<dirLen q := by
    have Hbig : n<H := by unfold H sectorThreshold; omega
    by_cases nz : i=0∧j=0
    · have h : inc q=inc p := by rw [eq]; ext <;> simp [w,minus,scale,nz]
      have eq' : q=p := by
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        apply Prod.ext <;> simp only [inc] at * <;> omega
      rwa [eq']
    · rcases (not_and_or.mp nz) with iNZ|jNZ
      · have lo : (H:Int)*D≤a' := ta.resolve_left iNZ
        have c := Int.mul_le_mul_of_nonneg_left (show 1≤(dirLen u:Int) by omega) a0
        rw [Int.mul_one] at c
        have bpos := Int.mul_nonneg b0 va0.le
        have e : D*(H:Int)≤D*(dirLen q:Int) := by rw [Int.mul_comm D]; omega
        have h := Int.le_of_mul_le_mul_left e uv
        omega
      · have lo : (H:Int)*D≤b' := tb.resolve_left jNZ
        have c := Int.mul_le_mul_of_nonneg_left (show 1≤(dirLen v:Int) by omega) b0
        rw [Int.mul_one] at c
        have apos := Int.mul_nonneg a0 ua0.le
        have e : D*(H:Int)≤D*(dirLen q:Int) := by rw [Int.mul_comm D]; omega
        have h := Int.le_of_mul_le_mul_left e uv
        omega
  have qSize : dirLen q≤2*n*sectorThreshold n M+Period G u+Period G v := by
    have au := Int.mul_le_mul_of_nonneg_right ab.le ua0.le
    have bv := Int.mul_le_mul_of_nonneg_right bb.le va0.le
    have e1 : ((H:Int)+tu)*D*dirLen u=D*((H:Int)*dirLen u+(tu:Int)*dirLen u) := by ring
    have e2 : ((H:Int)+tv)*D*dirLen v=D*((H:Int)*dirLen v+(tv:Int)*dirLen v) := by ring
    rw [e1] at au
    rw [e2] at bv
    have eu := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ua.2.1) hH
    have ev := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr va.2.1) hH
    have eqU : ((Period G u:Nat):Int)=(tu:Int)*dirLen u := by rfl
    have eqV : ((Period G v:Nat):Int)=(tv:Int)*dirLen v := by rfl
    have eqBound : ((2*n*sectorThreshold n M+Period G u+Period G v:Nat):Int)=
      2*((H:Int)*n)+(tu:Int)*dirLen u+(tv:Int)*dirLen v := by
        simp only [Int.ofNat_add,Int.ofNat_mul,eqU,eqV]
        change (2:Int)*n*H+(tu:Int)*dirLen u+(tv:Int)*dirLen v=_
        ring
    have m : D*(dirLen q:Int)≤D*((H:Int)*dirLen u+(tu:Int)*dirLen u)+
        D*((H:Int)*dirLen v+(tv:Int)*dirLen v) := by omega
    have e : D*((H:Int)*dirLen u+(tu:Int)*dirLen u)+D*((H:Int)*dirLen v+(tv:Int)*dirLen v)=
        D*((H:Int)*dirLen u+(H:Int)*dirLen v+(tu:Int)*dirLen u+(tv:Int)*dirLen v) := by ring
    rw [e] at m
    have d := Int.le_of_mul_le_mul_left m uv
    apply Int.ofNat_le.mp
    rw [eqBound]
    omega
  have scaledOldHeight (r : Fiber.G) : D*detN r p=a*detN r u+b*detN r v := by
    have h := congrArg (height (inc r)) scaledP
    rw [height_scale,height_add,height_scale,height_scale] at h
    exact h
  have scaledNewHeight (r : Fiber.G) : D*detN r q=a'*detN r u+b'*detN r v := by
    have h := congrArg (height (inc r)) scaledQ
    rw [height_scale,height_add,height_scale,height_scale] at h
    exact h
  have both : ∀ r,ActualDirection G r→
      ((M:Int)<detN r p∧(M:Int)<detN r q)∨
      (detN r p< -(M:Int)∧detN r q< -(M:Int)) := by
    intro r act
    rcases adj r act with po|ne
    · have h := scaled_margin_preserved D H M a b a' b' (detN r u) (detN r v)
        (detN r p) (detN r q) uv hm a0 b0 po.1 po.2.1 (scaledOldHeight r) (scaledNewHeight r) keepA keepB po.2.2
      exact Or.inl ⟨po.2.2,h⟩
    · have eq1 : D*(-detN r p)=a*(-detN r u)+b*(-detN r v) := by simp only [Int.mul_neg]; have h := scaledOldHeight r; omega
      have eq2 : D*(-detN r q)=a'*(-detN r u)+b'*(-detN r v) := by simp only [Int.mul_neg]; have h := scaledNewHeight r; omega
      have h := scaled_margin_preserved D H M a b a' b' (-detN r u) (-detN r v)
        (-detN r p) (-detN r q) uv hm a0 b0 (by have := ne.1; omega) (by have := ne.2.1; omega)
        eq1 eq2 keepA keepB (by have := ne.2.2; omega)
      exact Or.inr ⟨ne.2.2,by omega⟩
  have shift : CommonShift G (minus (inc q) (inc p)) := by
    have h : CommonShift G (plus (plus (0,0) (scale ((-i)*(tu:Int)) (inc u)))
        (scale ((-j)*(tv:Int)) (inc v))) :=
      CommonShift.add (CommonShift.add CommonShift.zero ua) va
    have e : minus (inc q) (inc p) =
        plus (plus (0,0) (scale ((-i)*(tu:Int)) (inc u))) (scale ((-j)*(tv:Int)) (inc v)) := by
      rw [eq]
      ext <;> simp [w,minus,scale,plus,Int.neg_mul] <;> omega
    rw [e]
    exact h
  exact ⟨q,q1,q2,qLong,qSize,(fun r ha=>Or.inr (both r ha)),
    (fun r ha h=>by rcases both r ha with p|ne <;> exact (by unfold Near at h; omega)),shift⟩

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.no_narrow_sector_trim
#print axioms ILR.G2Jan01.W1.scaled_margin_preserved
