import G2Jan01W1SupportGeneral

namespace ILR.G2Jan01.W1
open Fiber K2Skeleton
variable {n : Nat} {G : Graph n}

theorem len_inc (a : Fiber.G) : len (inc a)=(dirLen a:Int) := by simp [len,inc,dirLen,Int.ofNat_add]

theorem two_actual_nears {u v p : Fiber.G} {M : Nat}
    (hu : ActualDirection G u) (hv : ActualDirection G v)
    (dist : u≠v) (nu : Near M u p) (nv : Near M v p) :
    dirLen p≤2*n*M := by
  have neq : detN u v≠0 := fun h=>dist (primitive_parallel_eq hu.1 hv.1 h)
  have e := det_height_identity (inc u) (inc v) (inc p)
  simp only [len_inc] at e
  change detN u p*(dirLen v:Int)-detN v p*(dirLen u:Int)=detN u v*(dirLen p:Int) at e
  have uu : (0:Int)≤dirLen u := by omega
  have vv : (0:Int)≤dirLen v := by omega
  have un : (dirLen u:Int)≤n := Int.ofNat_le.mpr hu.2.1
  have vn : (dirLen v:Int)≤n := Int.ofNat_le.mpr hv.2.1
  have p0 : (0:Int)≤dirLen p := by omega
  have a := Int.mul_le_mul_of_nonneg_right nu.2 vv
  have b := Int.mul_le_mul_of_nonneg_right nu.1 vv
  have c := Int.mul_le_mul_of_nonneg_right nv.2 uu
  have d := Int.mul_le_mul_of_nonneg_right nv.1 uu
  have ucap := Int.mul_le_mul_of_nonneg_left un (show (0:Int)≤M by omega)
  have vcap := Int.mul_le_mul_of_nonneg_left vn (show (0:Int)≤M by omega)
  simp only [Int.neg_mul] at b d
  have upper : detN u v*(dirLen p:Int)≤2*(n:Int)*M := by
    rw [Int.mul_comm (2:Int) (n:Int),Int.mul_assoc]
    have eq : (n:Int)*(2*(M:Int))=2*((M:Int)*n) := by ring
    rw [eq]
    omega
  have lower : -(2*(n:Int)*M)≤detN u v*(dirLen p:Int) := by
    have eq : (2:Int)*n*M=2*((M:Int)*n) := by ring
    rw [eq]
    omega
  have final : (dirLen p:Int)≤2*(n:Int)*M := by
    by_cases sg : 0<detN u v
    · have m := Int.mul_le_mul_of_nonneg_right (show 1≤detN u v by omega) p0
      rw [Int.one_mul] at m
      exact m.trans upper
    · have m := Int.mul_le_mul_of_nonneg_right (show 1≤ -detN u v by omega) p0
      rw [Int.one_mul,Int.neg_mul] at m
      omega
  exact_mod_cast final

/-- At one narrow direction, another primitive direction has fixed far
orientation whenever the total length is above 2nM. -/
theorem unique_far_side {u v p : Fiber.G} {M : Nat}
    (hu : ActualDirection G u) (hv : ActualDirection G v)
    (near : Near M u p) (large : 2*n*M<dirLen p) :
    (0<detN v u→(M:Int)<detN v p) ∧ (detN v u<0→detN v p< -(M:Int)) := by
  have id := det_height_identity (inc v) (inc u) (inc p)
  simp only [len_inc] at id
  change detN v p*(dirLen u:Int)-detN u p*(dirLen v:Int)=detN v u*(dirLen p:Int) at id
  have uu : (0:Int)<dirLen u := Int.ofNat_lt.mpr (dirLen_pos hu.1)
  have vv : (0:Int)≤dirLen v := by omega
  have uN : (dirLen u:Int)≤n := Int.ofNat_le.mpr hu.2.1
  have vN : (dirLen v:Int)≤n := Int.ofNat_le.mpr hv.2.1
  have p0 : (0:Int)≤dirLen p := by omega
  have a := Int.mul_le_mul_of_nonneg_right near.2 vv
  have b := Int.mul_le_mul_of_nonneg_right near.1 vv
  rw [Int.neg_mul] at b
  have vc := Int.mul_le_mul_of_nonneg_left vN (show 0≤(M:Int) by omega)
  have uc := Int.mul_le_mul_of_nonneg_left uN (show 0≤(M:Int) by omega)
  have big : 2*((M:Int)*n)<dirLen p := by
    have h : ((2*n*M:Nat):Int)<dirLen p := Int.ofNat_lt.mpr large
    simp only [Int.ofNat_mul] at h
    have e : (2:Int)*n*M=2*((M:Int)*n) := by ring
    simpa only [show (↑(2:Nat):Int)=2 by decide,e] using h
  constructor
  · intro sg
    have po := Int.mul_le_mul_of_nonneg_right (show 1≤detN v u by omega) p0
    rw [Int.one_mul] at po
    have h : (M:Int)*(dirLen u:Int)<detN v p*(dirLen u:Int) := by omega
    exact Int.lt_of_mul_lt_mul_right h (by omega)
  · intro sg
    have po := Int.mul_le_mul_of_nonneg_right (show detN v u≤ -1 by omega) p0
    rw [Int.neg_one_mul] at po
    have h : detN v p*(dirLen u:Int)< -(M:Int)*(dirLen u:Int) := by
      rw [Int.neg_mul]; omega
    exact Int.lt_of_mul_lt_mul_right h (by omega)

def singleThreshold (n M : Nat) : Nat := max (faceThreshold n M) (2*n*M+1)

theorem period_positive_direction (u : Fiber.G) (a : ActualDirection G u) : 0<Period G u :=
    Nat.mul_pos (directionBank_positive G u a.1) (dirLen_pos a.1)

/-- Exact one-narrow compression of actual coordinates, not a rescaling
of the model. It pays one canonical directional period and no extra
factor n on that period. -/
theorem one_narrow_trim {u p : Fiber.G} {M : Nat}
    (act : ActualDirection G u) (near : Near M u p)
    (large : singleThreshold n M≤dirLen p) :
    ∃ q : Fiber.G, q.1≤p.1 ∧ q.2≤p.2 ∧
      dirLen q<singleThreshold n M+Period G u ∧
      Guard G M p q ∧ CommonShift G (minus (inc q) (inc p)) ∧
      faceThreshold n M≤dirLen q := by
  let H := singleThreshold n M
  let P := Period G u
  let T := directionBank (canonicalBank G u)
  let j := (dirLen p-H)/P
  let N := H+(dirLen p-H)%P
  have pp : 0<P := period_positive_direction u act
  have du : 0<dirLen u := dirLen_pos act.1
  have pL : P=T*dirLen u := rfl
  have nu : N<H+P := by
    have e := Nat.mod_lt (dirLen p-H) pp
    simp [N]
    omega
  have nh : H≤N := by simp [N]
  have pEq : dirLen p=N+j*P := by
    have e := Nat.mod_add_div (dirLen p-H) P
    have h : H≤dirLen p := large
    change (dirLen p-H)%P+P*j=dirLen p-H at e
    have h0 := Nat.sub_add_cancel h
    change dirLen p=H+(dirLen p-H)%P+j*P
    rw [Nat.mul_comm j P]
    omega
  let w : V := minus (inc p) (scale ((j:Int)*(T:Int)) (inc u))
  have jT : (0:Int)≤(j:Int)*(T:Int) := Int.mul_nonneg (Int.ofNat_nonneg j) (Int.ofNat_nonneg T)
  have lenw : len w=(N:Int) := by
    have en : dirLen p=N+(j*T)*dirLen u := by rw [pEq,pL,Nat.mul_assoc]
    have e : (p.1:Int)+(p.2:Int)=(N:Int)+(j:Int)*(T:Int)*((u.1:Int)+u.2) := by
      exact_mod_cast en
    unfold w
    simp only [len,minus,scale,inc]
    have z : (j:Int)*T*u.1+(j:Int)*T*u.2=(j:Int)*(T:Int)*((u.1:Int)+u.2) := by ring
    omega
  have hw : height (inc u) w=detN u p := by
    unfold w
    rw [height_sub,height_scale,height_self,mul_zero,sub_zero]
    rfl
  have Nlarge : 2*n*M<N := by
    have h := le_max_right (faceThreshold n M) (2*n*M+1)
    change 2*n*M+1≤H at h
    omega
  have NgeM : (M:Int)≤(N:Int) := by
    have np : 0<n := by
      have h := act.2.1
      omega
    have a := Nat.mul_le_mul_right M (show 1≤2*n by omega)
    rw [Nat.one_mul] at a
    exact Int.ofNat_le.mpr (a.trans (by omega))
  have hfirst : len (inc u)*w.1=(u.1:Int)*N-detN u p := by
    rw [←lenw,←hw]
    simp only [len,inc,height,Int.mul_add,Int.add_mul]
    ring
  have hsecond : len (inc u)*w.2=(u.2:Int)*N+detN u p := by
    rw [←lenw,←hw]
    simp only [len,inc,height,Int.mul_add,Int.add_mul]
    ring
  have hU : 0<len (inc u) := by rw [len_inc]; omega
  have w0 : 0≤w.1 := by
    by_cases z : u.1=0
    · simp [w,minus,inc,scale,z]
    · have m := Int.mul_le_mul_of_nonneg_right (show 1≤(u.1:Int) by omega) (show 0≤(N:Int) by omega)
      rw [Int.one_mul] at m
      have p : 0≤len (inc u)*w.1 := by rw [hfirst]; have h := near.2; omega
      by_cases h : 0≤w.1
      · exact h
      · exact False.elim (not_lt_of_ge p (Int.mul_neg_of_pos_of_neg hU (lt_of_not_ge h)))
  have w1 : 0≤w.2 := by
    by_cases z : u.2=0
    · simp [w,minus,inc,scale,z]
    · have m := Int.mul_le_mul_of_nonneg_right (show 1≤(u.2:Int) by omega) (show 0≤(N:Int) by omega)
      rw [Int.one_mul] at m
      have p : 0≤len (inc u)*w.2 := by rw [hsecond]; have h := near.1; omega
      by_cases h : 0≤w.2
      · exact h
      · exact False.elim (not_lt_of_ge p (Int.mul_neg_of_pos_of_neg hU (lt_of_not_ge h)))
  let q : Fiber.G := (w.1.toNat,w.2.toNat)
  have eq : inc q=w := Prod.ext (Int.toNat_of_nonneg w0) (Int.toNat_of_nonneg w1)
  have qlen : dirLen q=N := by
    apply Int.ofNat_inj.mp
    rw [←len_inc,eq,lenw]
  have qHeight : detN u q=detN u p := by
    change height (inc u) (inc q)=detN u p
    rw [eq,hw]
  have qMod : dirLen p%P=dirLen q%P := by rw [pEq,qlen,Nat.mul_comm j P,Nat.add_mul_mod_self_left]
  have shift : CommonShift G (minus (inc q) (inc p)) := by
    have z : CommonShift G (plus (0,0) (scale ((-(j:Int))*(T:Int)) (inc u))) :=
      CommonShift.add CommonShift.zero act
    have e : minus (inc q) (inc p)=plus (0,0) (scale ((-(j:Int))*(T:Int)) (inc u)) := by
      rw [eq]
      ext <;> simp [w,minus,scale,plus,Int.neg_mul]
    rw [e]
    exact z
  have guard : Guard G M p q := by
    intro v real
    classical
    by_cases same : v=u
    · subst v
      exact Or.inl ⟨qHeight.symm,qMod⟩
    · have pbig : 2*n*M<dirLen p := by omega
      have qbig : 2*n*M<dirLen q := by omega
      have qr : Near M u q := by rw [Near,qHeight]; exact near
      have sg := unique_far_side act real near pbig
      have tg := unique_far_side act real qr qbig
      have ne : detN v u≠0 := fun h=>same (primitive_parallel_eq real.1 act.1 h)
      by_cases positive : 0<detN v u
      · exact Or.inr (Or.inl ⟨sg.1 positive,tg.1 positive⟩)
      · exact Or.inr (Or.inr ⟨sg.2 (by omega),tg.2 (by omega)⟩)
  have q1 : q.1≤p.1 := by
    have m := Int.mul_nonneg jT (show 0≤(u.1:Int) by omega)
    have e := congrArg Prod.fst eq
    simp only [inc,w,minus,scale] at e
    omega
  have q2 : q.2≤p.2 := by
    have m := Int.mul_nonneg jT (show 0≤(u.2:Int) by omega)
    have e := congrArg Prod.snd eq
    simp only [inc,w,minus,scale] at e
    omega
  refine ⟨q,q1,q2,by rw [qlen]; exact nu,guard,shift,?_⟩
  rw [qlen]
  exact (le_max_left _ _).trans nh

end ILR.G2Jan01.W1

#print axioms ILR.G2Jan01.W1.one_narrow_trim
#print axioms ILR.G2Jan01.W1.two_actual_nears
#print axioms ILR.G2Jan01.W1.unique_far_side
