import G2Jan01StrictDiamondWords

namespace ILR.G2Jan01.Strict

def railN : Nat→Nat
  | 0=>5
  | k+1=>4+railN k

theorem railN_exact (k : Nat) : railN k=4*k+5 := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [railN,ih]; omega

def railRoot (k : Nat) : Fin (railN k) := ⟨0,by rw [railN_exact]; omega⟩
def railSink (k : Nat) : Fin (railN k) := ⟨railN k-1,by rw [railN_exact]; omega⟩

/-- k genuine four-state diamonds followed by one genuine five-state
terminal diamond; the only shared step between blocks is a real blue
bridge edge. State sets are disjoint and the cost is 4k+5. -/
def diamondRail : (k : Nat)→Graph (railN k)
  | 0=>diamond5
  | k+1=>oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false

@[simp] theorem rail_root_zero : railRoot 0=(0:Fin 5) := rfl
@[simp] theorem rail_sink_zero : railSink 0=(4:Fin 5) := rfl

theorem rail_root_succ (k : Nat) : railRoot (k+1)=(0:Fin 4).castAdd (railN k) := rfl
theorem rail_sink_succ (k : Nat) : railSink (k+1)=(railSink k).natAdd 4 := by
  apply Fin.ext
  simp [railSink,railN,railN_exact]

def RailHit (k r b : Nat) : Prop :=
  ∃ p : List (Step (railN k)),Trace (diamondRail k) (railRoot k) p (railSink k) ∧
    redCount p=r ∧ blueCount p=b

theorem rail_hit_zero (r b : Nat) : RailHit 0 r b ↔ b=1 ∧ (r=0∨r=3) := by
  constructor
  · rintro ⟨p,t,hr,hb⟩
    have c := d5_counts t
    omega
  · rintro ⟨rfl,hr⟩
    exact d5_realize _ hr

theorem rail_hit_succ (k r b : Nat) :
    RailHit (k+1) r b ↔
    ∃ x y z : Nat,(x=0∨x=2) ∧ RailHit k y z ∧ r=x+y ∧ b=z+2 := by
  constructor
  · rintro ⟨p,t,hr,hb⟩
    rw [rail_root_succ,rail_sink_succ] at t
    change Trace (oneBridgeGraph diamond4 (diamondRail k) 3 (railRoot k) false)
      ((0:Fin 4).castAdd (railN k)) p ((railSink k).natAdd 4) at t
    obtain ⟨l,q,tl,tq,rh,bh⟩ := bridge_trace_counts t
    have h := d4_counts tl
    refine ⟨redCount l,redCount q,blueCount q,h.2,⟨q,tq,rfl,rfl⟩,?_⟩
    simp at rh bh
    omega
  · rintro ⟨x,y,z,hx,⟨q,tq,qr,qb⟩,rr,bb⟩
    obtain ⟨l,tl,lr,lb⟩ := d4_realize x hx
    let p : List (Step (railN (k+1))) :=
      l.map (liftL (railN k))++[(false,(railRoot k).natAdd 4)]++q.map (liftR 4)
    have tr : Trace (diamondRail (k+1)) (railRoot (k+1)) p (railSink (k+1)) := by
      rw [rail_root_succ,rail_sink_succ]
      exact bridge_trace_assemble (G:=diamond4) (H:=diamondRail k) (a:=3)
        (b:=railRoot k) (red:=false) tl tq
    refine ⟨p,tr,?_⟩
    simp [p,redCount,blueCount,lr,lb,qr,qb]
    omega

/-- This is universal reachability from actual rail root to actual sink
in its exact 4k+5-state graph. The two colors are exact, in both directions. -/
theorem rail_hit_iff (k r b : Nat) :
    RailHit k r b ↔ b=2*k+1 ∧ ∃ i : Nat,i≤k ∧ (r=2*i∨r=2*i+3) := by
  induction k generalizing r b with
  | zero =>
    rw [rail_hit_zero]
    constructor
    · rintro ⟨hb,hr⟩
      exact ⟨hb,0,le_rfl,by simp; exact hr⟩
    · rintro ⟨hb,i,ik,hr⟩
      have e : i=0 := by omega
      exact ⟨hb,by simpa [e] using hr⟩
  | succ k ih =>
    rw [rail_hit_succ]
    constructor
    · rintro ⟨x,y,z,hx,hy,rr,bb⟩
      obtain ⟨zb,i,ik,ir⟩ := (ih y z).1 hy
      rcases hx with rfl|rfl
      · exact ⟨by omega,i,by omega,by omega⟩
      · exact ⟨by omega,i+1,by omega,by omega⟩
    · rintro ⟨bb,i,ik,ir⟩
      by_cases zero : i=0
      · have iy : r=0∨r=3 := by omega
        have h := (ih r (2*k+1)).2 ⟨rfl,0,Nat.zero_le _,by simp; exact iy⟩
        exact ⟨0,r,2*k+1,Or.inl rfl,h,by omega,by omega⟩
      · have ip : i-1≤k := by omega
        have r2 : 2≤r := by omega
        have ity : r-2=2*(i-1)∨r-2=2*(i-1)+3 := by omega
        have h := (ih (r-2) (2*k+1)).2 ⟨rfl,i-1,ip,ity⟩
        exact ⟨2,r-2,2*k+1,Or.inr rfl,h,by omega,by omega⟩

/-- Exactly the red hole set {1,2k+2} within its full interval, and one
fixed blue count 2k+1. No all-state independence or selector claim. -/
theorem rail_two_holes (k r b : Nat) :
    RailHit k r b ↔ b=2*k+1 ∧ r≤2*k+3 ∧ r≠1 ∧ r≠2*k+2 := by
  rw [rail_hit_iff]
  constructor
  · rintro ⟨bb,i,ik,ir⟩
    exact ⟨bb,by omega,by omega,by omega⟩
  · rintro ⟨bb,rb,n1,n2⟩
    refine ⟨bb,?_⟩
    by_cases even : r%2=0
    · exact ⟨r/2,by omega,Or.inl (by omega)⟩
    · exact ⟨(r-3)/2,by omega,Or.inr (by omega)⟩

end ILR.G2Jan01.Strict
#print axioms ILR.G2Jan01.Strict.railN_exact
#print axioms ILR.G2Jan01.Strict.rail_hit_succ
#print axioms ILR.G2Jan01.Strict.rail_hit_iff
#print axioms ILR.G2Jan01.Strict.rail_two_holes

