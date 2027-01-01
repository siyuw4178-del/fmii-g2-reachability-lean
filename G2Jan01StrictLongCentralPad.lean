import G2Jan01StrictLongCentralCRT
import G2Jan01StrictLongCentralAttach

namespace ILR.G2Jan01.Strict.LongCentral
open ILR.G2Jan01 ILR.G2Jan01.Strict ILR.G2Jan01.Sparse
variable {d X m k : Nat} {G : Graph (cost d X+m)}

abbrev lastAddress (d X : Nat) : Fin (cost d X) := ⟨5*d+4+X,by unfold cost;omega⟩
abbrev oldAddress : Fin (cost d X+m) := (lastAddress d X).castAdd m

theorem address_exact (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (x y : Nat) :
    Walk G (single rootFull) x y oldAddress ↔ x=X ∧ y=d+1 := by
  constructor
  · intro p
    have h := walk_sound hd (left_walk_restrict C p (lastAddress d X) rfl)
    change Info d X (5*d+4+X) x y at h
    unfold Info at h
    rcases h with h|h|⟨t,j,jt,je,jx,jy⟩|⟨h,t,tx,ty⟩|h|h|h|h|h|h
    all_goals omega
  · rintro ⟨hx,hy⟩
    subst x
    subst y
    have p := horizontal_walk fit (X-(d+2)) (by omega)
    have e : horizontal (d+2+(X-(d+2))) (by omega) = lastAddress d X := Fin.ext (by change 5*d+4+(d+2+(X-(d+2)))=5*d+4+X;omega)
    rw [e] at p
    apply left_walk_lift C
    convert p using 1
    omega

def redTail (k : Nat) : Graph k :=
  ⟨fun u v=>decide (u.val+1=v.val),fun _ _=>false⟩
abbrev tailRoot (pos : 0<k) : Fin k := ⟨0,pos⟩

theorem tail_walk (pos : 0<k) (v : Fin k) (x y : Nat) :
    Walk (redTail k) (single (tailRoot pos)) x y v ↔ x=v.val ∧ y=0 := by
  constructor
  · intro w
    induction w with
    | @start v h=>
      have e : v=tailRoot pos := by simpa [single] using h
      simp [e]
    | red _ h ih=>
      have e : _ := of_decide_eq_true h
      change _+1=_ at e
      omega
    | blue _ h _=>contradiction
  · rintro ⟨rfl,rfl⟩
    have h : ∀ j (fit : j<k),Walk (redTail k) (single (tailRoot pos)) j 0 ⟨j,fit⟩ := by
      intro j
      induction j with
      | zero=>intro h;exact .start (by simp [single])
      | succ j ih=>
        intro fit
        exact .red (ih (by omega)) (by simp [redTail])
    exact h v.val v.isLt

noncomputable abbrev padded (G : Graph (cost d X+m)) (pos : 0<k) :=
  oneBridgeGraph G (redTail k) oldAddress (tailRoot pos) true
abbrev padRoot : Fin (cost d X+m+k) := rootFull.castAdd k
noncomputable def padInputs (d X m k : Nat) : Inputs (cost d X+m+k) 1 :=
  fun _=>⟨single padRoot,empty⟩

theorem pad_input (pos : 0<k) (x y : Nat) (v : Fin (cost d X+m+k)) :
    inputSet (padded G pos) (padInputs d X m k 0) (x+1) y v=true ↔
      Walk (padded G pos) (single padRoot) x y v := by
  rw [inputSet_iff_walk]
  constructor
  · intro p
    cases p with
    | red h=>exact h
    | blue h=>exact False.elim (ClockMask.walk_empty h)
  · intro h;exact .red h

theorem pad_left_walk (pos : 0<k) (x y : Nat) (v : Fin (cost d X+m)) :
    Walk (padded G pos) (single padRoot) x y (v.castAdd k) ↔
      Walk G (single rootFull) x y v := by
  constructor
  · intro h
    obtain ⟨p,tr,rx,byy⟩ := ClockMask.walk_from_root_trace h
    rcases bridge_trace_cases tr with ⟨l,r,q,el,er,eq,ht⟩|⟨l,r,q,el,er,eq,ht⟩|
      ⟨l,r,q,s,el,er,eq,hl,hr⟩
    · have rootEq : l=rootFull := by
        apply Fin.ext
        have h := congrArg (fun z : Fin (cost d X+m+k)=>z.val) el.symm
        exact h
      have endEq : r=v := by
        apply Fin.ext
        have h := congrArg (fun z : Fin (cost d X+m+k)=>z.val) er.symm
        exact h
      subst l;subst r
      have a := ClockMask.walk_of_trace ht
      rw [eq,red_liftL] at rx
      rw [eq,blue_liftL] at byy
      rwa [rx,byy] at a
    · exact False.elim (left_right_ne rootFull l el)
    · exact False.elim (left_right_ne v r er)
  · intro h
    obtain ⟨q,t,rx,byy⟩ := ClockMask.walk_from_root_trace h
    have tr : Trace (padded G pos) padRoot (q.map (liftL k)) (v.castAdd k) :=
      lift_trace_left t
    simpa only [red_liftL,blue_liftL,rx,byy] using ClockMask.walk_of_trace tr

theorem pad_right_walk (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (pos : 0<k)
    (x y : Nat) (v : Fin k) :
    Walk (padded G pos) (single padRoot) x y (v.natAdd (cost d X+m)) ↔ x=X+1+v.val ∧ y=d+1 := by
  constructor
  · intro h
    obtain ⟨p,tr,rx,ry⟩ := ClockMask.walk_from_root_trace h
    obtain ⟨l,r,tl,hr,er,eb⟩ := bridge_trace_counts tr
    have q := (address_exact hd fit C _ _).mp (ClockMask.walk_of_trace tl)
    have t := (tail_walk pos v _ _).mp (ClockMask.walk_of_trace hr)
    simp [q.1,q.2,t.1,t.2] at er eb
    omega
  · intro h
    have l := (address_exact hd fit C X (d+1)).mpr ⟨rfl,rfl⟩
    obtain ⟨a,ha,ar,ab⟩ := ClockMask.walk_from_root_trace l
    have r := (tail_walk pos v v.val 0).mpr ⟨rfl,rfl⟩
    obtain ⟨b,hb,br,bb⟩ := ClockMask.walk_from_root_trace r
    have tr : Trace (padded G pos) padRoot
      (a.map (liftL k)++[(true,(tailRoot pos).natAdd (cost d X+m))]++b.map (liftR (cost d X+m)))
        (v.natAdd (cost d X+m)) := bridge_trace_assemble ha hb
    have p := ClockMask.walk_of_trace tr
    simp [redCount,blueCount,ar,ab,br,bb] at p
    convert p using 1 <;> omega

theorem beyond_last_no_hit (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (x : Nat) (far : X<x) (v : Fin (cost d X+m)) :
    ¬Walk G (single rootFull) x (d+1) v := by
  intro p
  rcases fin_join_cases v with ⟨v,rfl⟩|⟨v,rfl⟩
  · have q := walk_sound hd (left_walk_restrict C p v rfl)
    have fitV := v.isLt
    unfold Info cost at *
    rcases q with q|q|⟨t,j,jt,je,jx,jy⟩|⟨q,t,tx,ty⟩|q|q|q|q|q|q
    all_goals try omega
    all_goals
      by_cases z : t=0
      · simp [z] at *
        omega
      · have h := Nat.mul_le_mul_left d (show 1≤t by omega)
        rw [Nat.mul_one] at h
        omega
  · have q := branch_not_early hd C A p v rfl
    omega

theorem old_point_survives (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G)
    (pos : 0<k) {v : Fin (cost d X+m)} (x y : Nat)
    (quiet : x≤X ∨ y≠d+1) (iso : IsPoint (inputSet G (inputsFull d X m 0) (x+1) y) v) :
    IsPoint (inputSet (padded G pos) (padInputs d X m k 0) (x+1) y) (v.castAdd k) := by
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [pad_input]
  simp only [single,decide_eq_true_eq]
  constructor
  · intro h
    rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
    · have p := (full_input x y w).mpr ((pad_left_walk pos x y w).mp h)
      rw [iso w] at p
      have e : w=v := by simpa [single] using p
      rw [e]
    · have e := (pad_right_walk hd fit C pos x y w).mp h
      omega
  · intro e
    subst w
    exact (pad_left_walk pos x y v).mpr ((full_input x y v).mp iso.hit)

theorem tail_point (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) (A : AddressOnly G)
    (pos : 0<k) (v : Fin k) :
    IsPoint (inputSet (padded G pos) (padInputs d X m k 0) (X+1+v.val+1) (d+1))
      (v.natAdd (cost d X+m)) := by
  intro w
  apply Bool.eq_iff_iff.mpr
  rw [pad_input]
  simp only [single,decide_eq_true_eq]
  constructor
  · intro p
    rcases fin_join_cases w with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact False.elim (beyond_last_no_hit hd fit C A _ (by omega) w
        ((pad_left_walk pos _ _ w).mp p))
    · have h := (pad_right_walk hd fit C pos _ _ w).mp p
      have e : w=v := Fin.ext (by omega)
      rw [e]
  · intro e
    subst w
    exact (pad_right_walk hd fit C pos _ _ v).mpr ⟨rfl,rfl⟩

theorem padded_target_first (hd : 3≤d) (fit : d+2≤X) (C : CentralExtension G) {P : Nat}
    (pp : 0<P) (res : BranchResidues G P) (pos : 0<k) :
    IsPoint (inputSet (padded G pos) (padInputs d X m k 0) (d+d*P+1) (d+1+d*P))
      (targetFull.castAdd k) ∧
    (∀ i j,IsPoint (inputSet (padded G pos) (padInputs d X m k 0) i j) (targetFull.castAdd k)→
      2 * (d + 1 + d * P) ≤ i + j) := by
  refine ⟨old_point_survives hd fit C pos _ _ (Or.inr (by have h := Nat.mul_pos (show 0<d by omega) pp;omega))
    (target_first hd C res pp).1,?_⟩
  intro i j iso
  cases i with
  | zero=>
    have h := iso.hit
    rw [inputSet_iff_walk] at h
    cases h with
    | blue h=>exact False.elim (ClockMask.walk_empty h)
  | succ x=>
    have old : IsPoint (inputSet G (inputsFull d X m 0) (x+1) j) targetFull := by
      intro v
      apply Bool.eq_iff_iff.mpr
      rw [full_input]
      simp only [single,decide_eq_true_eq]
      constructor
      · intro p
        have h := (pad_input pos x j (v.castAdd k)).mpr ((pad_left_walk pos x j v).mpr p)
        rw [iso (v.castAdd k)] at h
        have e : v.castAdd k=targetFull.castAdd k := by simpa [single] using h
        apply Fin.ext
        exact congrArg (fun z : Fin (cost d X+m+k)=>z.val) e
      · intro h
        subst v
        exact (pad_left_walk pos x j _).mp ((pad_input pos x j _).mp iso.hit)
    exact target_minimum hd C P res _ _ old

end ILR.G2Jan01.Strict.LongCentral
#print axioms ILR.G2Jan01.Strict.LongCentral.address_exact
#print axioms ILR.G2Jan01.Strict.LongCentral.pad_left_walk
#print axioms ILR.G2Jan01.Strict.LongCentral.pad_right_walk
#print axioms ILR.G2Jan01.Strict.LongCentral.old_point_survives
#print axioms ILR.G2Jan01.Strict.LongCentral.tail_point
#print axioms ILR.G2Jan01.Strict.LongCentral.padded_target_first

