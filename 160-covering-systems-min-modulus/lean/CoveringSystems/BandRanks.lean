import CoveringSystems.BandConvex

namespace CoveringSystems.BandSieve

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n+n

theorem triangle_twice (n : Nat) : 2*triangular n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangular,Nat.mul_add,ih]; cases n <;> simp [Nat.add_mul,Nat.mul_add] <;> omega

theorem triangle_halved (n : Nat) : n*(n-1)/2=triangular n := by
  rw [← triangle_twice]; omega

def rankTotal : List Nat → Nat
  | [] => 0
  | _::xs => rankTotal xs+xs.sum

private theorem sum_bound (xs : List Nat) (w : Nat) (high : ∀ x∈xs,x≤w) : xs.sum≤xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have H := ih (fun q hq => high q (by simp [hq]))
    have A := high x (by simp); simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

private theorem sum_lower (xs : List Nat) (w : Nat) (low : ∀ x∈xs,w≤x) : xs.length*w≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have H := ih (fun q hq => low q (by simp [hq]))
    have A := low x (by simp); simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bounds on the rank-weighted sum of prime offsets using only the number,
sum, interval width, and increasing order of the primes. -/
theorem rank_limits (xs : List Nat) (w : Nat) (ascending : xs.Pairwise (·≤·)) (high : ∀ x∈xs,x≤w) :
    (xs.length-1)*xs.sum≤2*rankTotal xs ∧ rankTotal xs≤(xs.length-1)*xs.sum ∧
    rankTotal xs≤triangular xs.length*w ∧ xs.length*xs.sum≤triangular (xs.length+1)*w+rankTotal xs := by
  induction xs with
  | nil => simp [rankTotal,triangular]
  | cons x xs ih =>
    have sub := fun q hq => high q (List.mem_cons_of_mem x hq)
    have ⟨floor,ceil,bound,complement⟩ := ih (List.pairwise_cons.mp ascending).2 sub
    have low := sum_lower xs x (List.pairwise_cons.mp ascending).1
    have cap := sum_bound xs w sub
    have v := high x (by simp)
    have nx := Nat.mul_le_mul_left (xs.length+1) v
    have xx : xs.length*xs.sum=(xs.length-1)*xs.sum+xs.sum := by
      cases xs with
      | nil => simp
      | cons y ys => simp only [List.length_cons,Nat.add_sub_cancel,Nat.succ_mul]
    simp only [rankTotal,List.length_cons,List.sum_cons,Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul,Nat.one_mul,
      triangular] at *
    refine ⟨by omega,?_,by omega,by omega⟩
    have h := Nat.zero_le (xs.length*x); omega

end CoveringSystems.BandSieve
