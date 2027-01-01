import G2Jan01K2GroupedGuard

namespace ILR.G2Jan01.Fiber

theorem mass_perm {a b : List G} (h : a.Perm b) : mass a=mass b := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    change mass ([x]++_) = mass ([x]++_)
    rw [mass_append,mass_append,ih]
  | swap x y xs =>
    apply Prod.ext <;> simp [mass,inc,parikhSum,Int.ofNat_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  | trans a b ha hb => exact ha.trans hb

theorem fee_append (a b : List G) : fee (a++b)=fee a+fee b := by
  simp [fee,parikhSum_append]
  omega

theorem fee_positive_count (xs : List G) (pos : ∀ v∈xs, 0<v.1+v.2) : xs.length≤fee xs := by
  induction xs with
  | nil => simp [fee,parikhSum]
  | cons x xs ih =>
    have q := pos x (by simp)
    have r := ih (fun v h => pos v (List.mem_cons_of_mem _ h))
    simp only [fee,parikhSum,List.length_cons] at r ⊢
    omega

theorem protect_prefix (xs : List G) (n base : Nat) (pos : ∀ v∈xs, 0<v.1+v.2)
    (long : n<base+fee xs) :
    (xs.take (n+1)).length≤n+1 ∧ n<base+fee (xs.take (n+1)) := by
  have h : (xs.take (n+1)).length=min (n+1) xs.length := List.length_take
  constructor
  · omega
  · by_cases enough : n+1≤xs.length
    · have p := fee_positive_count (xs.take (n+1)) (fun v h =>pos v (List.mem_of_mem_take h))
      rw [List.length_take_of_le enough] at p
      omega
    · have q : xs.take (n+1)=xs := List.take_of_length_le (by omega)
      rwa [q]

theorem prefix_crossing (f : α→Nat) (xs : List α) (B : Nat)
    (pos : ∀ x∈xs, 0<f x) (big : B<weights f xs) :
    ∃ keep del : List α, xs=keep++del ∧ keep.length≤B+1 ∧ B<weights f keep := by
  induction xs generalizing B with
  | nil => simp [weights] at big
  | cons a xs ih =>
    have apos := pos a (by simp)
    by_cases high : B<f a
    · exact ⟨[a],xs,rfl,by simp,by simpa [weights] using high⟩
    · have r : B-f a<weights f xs := by simp [weights,List.sum_cons] at big ⊢; omega
      obtain ⟨k,d,eq,kl,kx⟩ := ih (B-f a) (fun x h=>pos x (List.mem_cons_of_mem _ h)) r
      refine ⟨a::k,d,by simp [eq],?_,?_⟩
      · simp only [List.length_cons]; omega
      · simp [weights,List.sum_cons] at kx ⊢
        omega

/-- Exact selected negative mass reaches the threshold with ≤B+1 genuine
generators while retaining membership and the complete original mass. -/
theorem negative_cut (f : G→Nat) (xs : List G) (B : Nat)
    (bad : G→Bool)
    (positive : ∀ x∈xs, bad x=true → 0<f x)
    (large : B<weights f (xs.filter bad)) :
    ∃ keep del : List G, keep.length≤B+1 ∧ B<weights f keep ∧
      (∀ x∈keep, x∈xs ∧ bad x=true) ∧ (∀ x∈del, x∈xs) ∧
      mass xs=plus (mass keep) (mass del) := by
  obtain ⟨k,d,eq,kl,kx⟩ := prefix_crossing f (xs.filter bad) B
    (fun x hx=>positive x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2) large
  let good := xs.filter (fun x=> !bad x)
  have orig := List.filter_append_perm bad xs
  rw [eq] at orig
  have perm : (k++(d++good)).Perm xs := by rw [←List.append_assoc]; exact orig
  have h := mass_perm perm
  rw [mass_append] at h
  refine ⟨k,d++good,kl,kx,?_,?_,h.symm⟩
  · intro x hx
    have e : x∈xs.filter bad := by rw [eq]; exact List.mem_append.mpr (Or.inl hx)
    exact List.mem_filter.mp e
  · intro x hx
    exact perm.mem_iff.mp (List.mem_append.mpr (Or.inr hx))

end ILR.G2Jan01.Fiber
#print axioms ILR.G2Jan01.Fiber.protect_prefix
#print axioms ILR.G2Jan01.Fiber.negative_cut
