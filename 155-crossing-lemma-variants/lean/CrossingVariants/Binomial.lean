import CrossingVariants.Convex
namespace CrossingVariants

theorem bin_linear (q a b : Q) (k) (f g : Nat → Q) (d : Nat) :
    binomial q k (fun i => a*f i + b*g i) d = a*binomial q k f d+b*binomial q k g d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [binomial_succ,ih,ih,binomial_succ,binomial_succ]; unfold mix; grind

theorem bin_const (q a : Q) (k d) : binomial q k (fun _ => a) d = a := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [binomial_succ,ih,ih]; unfold mix; grind

theorem bin_shift (q : Q) (k) (f : Nat → Q) (u d : Nat) :
    binomial q k (fun i => f (i+u)) d = binomial q k f (d+u) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [binomial_succ,ih,ih,binomial_succ]; simp [Nat.add_right_comm]

theorem bin_congr (q : Q) (k : Nat) (f g : Nat → Q) (d : Nat) (h : ∀ i, d ≤ i → f i = g i) :
    binomial q k f d = binomial q k g d := by
  induction k generalizing d with
  | zero => exact h d (by omega)
  | succ k ih => rw [binomial_succ,binomial_succ,ih d h,ih (d+1) (by intro i hi; exact h i (by omega))]

/-- Counting a distinguished success in two ways. -/
theorem size_bias (q : Q) (k : Nat) (f : Nat → Q) (d : Nat) :
    binomial q (k+1) (fun i => (i : Q)*f i) d =
      (d : Q)*binomial q (k+1) f d+((k : Q)+1)*q*binomial q k f (d+1) := by
  induction k generalizing d with
  | zero => simp [binomial,independent,mix]; grind
  | succ k ih =>
    rw [binomial_succ q (k+1),ih,ih,binomial_succ q (k+1) f d,binomial_succ q k f (d+1)]
    unfold mix; grind

def atom (j i : Nat) : Q := if i = j then 1 else 0
def pmf (q : Q) (k j : Nat) := binomial q k (atom j) 0

theorem zero_law (q : Q) (k : Nat) : pmf q k 0 = (1-q)^k := by
  induction k with
  | zero => simp [pmf,binomial,independent,atom]
  | succ k ih =>
    have zero := bin_congr q k (atom 0) (fun _ => 0) 1 (by intro i hi; simp [atom,show i ≠ 0 by omega])
    change binomial q (k+1) (atom 0) 0 = _
    rw [binomial_succ,zero,bin_const,← zero_law_aux,Rat.pow_succ,ih]; unfold mix; grind
where
  zero_law_aux (q : Q) (k : Nat) : pmf q k 0 = binomial q k (atom 0) 0 := rfl

theorem reciprocal_binomial (q : Q) (hq : 0 < q) (k : Nat) :
    binomial q k (fun i => 1/((i : Q)+1)) 0 = (1-(1-q)^(k+1))/(((k : Q)+1)*q) := by
  let f := fun i : Nat => (1 : Q)/(i : Q)
  have succ (i : Nat) : f (i+1) = 1/((i : Q)+1) := by dsimp [f]; congr 1; grind
  have eq (i : Nat) : (i : Q)*f i = 1*(1 : Q)+(-1)*atom 0 i := by
    cases i with
    | zero => simp [f,atom]; grind
    | succ i =>
      have nz : ((i+1 : Nat) : Q) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      have := Rat.div_mul_cancel (a := 1) nz
      simp only [f,atom,Nat.succ_ne_zero,ite_false]; grind
  have bias := size_bias q k f 0
  rw [bin_congr q _ _ _ _ (fun i _ => eq i),bin_linear,bin_const,← zero_law_aux,zero_law] at bias
  have shift := bin_shift q k f 1 0
  simp only [succ,Nat.zero_add] at shift
  have hk : (0 : Q) ≤ k := by exact_mod_cast Nat.zero_le k
  have nz : ((k : Q)+1)*q ≠ 0 := by have := Rat.mul_pos (show 0 < (k : Q)+1 by grind) hq; grind
  have div := Rat.div_mul_cancel (a := 1-(1-q)^(k+1)) nz
  grind
where
  zero_law_aux (q : Q) (k : Nat) : pmf q k 0 = binomial q k (atom 0) 0 := rfl

theorem pmf_succ_ratio {q : Q} (hu : q < 1) (k j : Nat) :
    pmf q k (j+1) = pmf q k j * (((k : Q)-j)*q/(((j : Q)+1)*(1-q))) := by
  cases k with
  | zero =>
    by_cases hj : j=0 <;> simp [pmf,binomial,independent,atom,hj] <;> grind
  | succ k =>
    have indicator (i : Nat) : (i : Q)*atom (j+1) i = ((j : Q)+1)*atom (j+1) i+0*(0 : Q) := by
      by_cases h : i = j+1 <;> simp [atom,h] <;> grind
    have bias := size_bias q k (atom (j+1)) 0
    rw [bin_congr q _ _ _ _ (fun i _ => indicator i),bin_linear] at bias
    have shift := bin_shift q k (atom (j+1)) 1 0
    have ae (i : Nat) : atom (j+1) (i+1) = atom j i := by simp [atom]
    simp only [ae,Nat.zero_add] at shift
    change _ = _*binomial q (k+1) (atom (j+1)) 0+_ at bias
    have indicator' (i : Nat) : (i : Q)*atom j i = (j : Q)*atom j i+0*(0 : Q) := by
      by_cases h : i = j <;> simp [atom,h] <;> grind
    have b := size_bias q k (atom j) 0
    rw [bin_congr q _ _ _ _ (fun i _ => indicator' i),bin_linear] at b
    have trial := binomial_succ q k (atom j) 0
    simp only [mix,Nat.zero_add] at trial
    have hj : (0 : Q) ≤ j := by exact_mod_cast Nat.zero_le j
    have nz : ((j : Q)+1)*(1-q) ≠ 0 := by have := Rat.mul_pos (show 0 < (j : Q)+1 by grind) (show 0 < 1-q by grind); grind
    have div := Rat.div_mul_cancel (a := (((k+1 : Nat) : Q)-j)*q) nz
    unfold pmf; grind

def binFactor (k : Nat) (q : Q) : Nat → Q
  | 0 => 1
  | j+1 => binFactor k q j * (((k : Q)-j)*q/(((j : Q)+1)*(1-q)))

theorem pmf_factor {q : Q} (hu : q < 1) (k j : Nat) :
    pmf q k j = (1-q)^k*binFactor k q j := by
  induction j with
  | zero => rw [zero_law]; simp [binFactor]
  | succ j ih => rw [pmf_succ_ratio hu,ih,binFactor]; grind

def tailWeight (a : Q) (t : Nat) := ((t : Q)+1)*(a-(t : Q)/2)

theorem weight_prefix {a : Q} {t : Nat} (lo : (t : Q) ≤ a) (hi : a ≤ (t : Q)+1) (i : Nat) :
    prefixSum (gain a) i = tailWeight a (min i t) := by
  induction i with
  | zero => have ht : (0 : Q) ≤ t := by exact_mod_cast Nat.zero_le t
            simp [gain,prefixSum,tailWeight]; grind
  | succ i ih =>
    rw [prefixSum,ih]
    by_cases h : i < t
    · have h' : (i+1 : Q) ≤ t := by exact_mod_cast h
      rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
      unfold gain tailWeight; grind
    · have h' : (t : Q) ≤ i := by exact_mod_cast (show t ≤ i by omega)
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
      unfold gain; grind

def lowCorrection (a : Q) (t j : Nat) := a-(j : Q)/2-tailWeight a t/((j : Q)+1)

def correct (c : Nat → Q) (t : Nat) (i : Nat) := total (List.range t) (fun j => c j*atom j i)

theorem correct_point (c : Nat → Q) (t i : Nat) : correct c t i = if i < t then c i else 0 := by
  induction t with
  | zero => simp [correct]
  | succ t ih =>
    have e : correct c (t+1) i = correct c t i+c t*atom t i := by
      simp [correct,total,List.range_succ,List.sum_append,Rat.add_zero]
    rw [e,ih]; unfold atom
    by_cases h : i=t <;> by_cases u : i<t <;> simp [h,u,show (i<t+1) ↔ (i=t ∨ i<t) by omega] <;> grind

theorem priority_expansion {a : Q} {t : Nat} (lo : (t : Q) ≤ a) (hi : a ≤ (t : Q)+1) (i : Nat) :
    priority a i = tailWeight a t*(1/((i : Q)+1))+correct (lowCorrection a t) t i := by
  rw [correct_point]; unfold priority rankMean
  rw [weight_prefix lo hi]
  have hi' : (0 : Q) ≤ i := by exact_mod_cast Nat.zero_le i
  have nz : (i : Q)+1 ≠ 0 := by grind
  split
  · rename_i h; rw [Nat.min_eq_left (by omega)]
    unfold lowCorrection tailWeight; grind
  · rename_i h; rw [Nat.min_eq_right (by omega)]; grind

theorem bin_total (xs : List α) (f : α → Nat → Q) (k d : Nat) (q : Q) :
    binomial q k (fun i => total xs fun j => f j i) d = total xs (fun j => binomial q k (f j) d) := by
  induction xs with
  | nil => exact bin_const q 0 k d
  | cons j js ih =>
    simp only [total_cons]
    have := bin_linear q 1 1 k (f j) (fun i => total js fun x => f x i) d
    simpa [Rat.one_mul,ih] using this

def correctionSlope (a q : Q) (t k : Nat) := total (List.range t) fun j => lowCorrection a t j * binFactor k q j

def weightValue (a q : Q) (t k : Nat) (power : Q) :=
  tailWeight a t*(1-power*(1-q))/(((k : Q)+1)*q)+power*correctionSlope a q t k

theorem sampled_weight_closed {a q : Q} {t : Nat} (lo : (t : Q) ≤ a) (hi : a ≤ (t : Q)+1)
    (hq : 0 < q) (hu : q < 1) (k : Nat) :
    binomial q k (priority a) 0 = weightValue a q t k ((1-q)^k) := by
  have ex (i : Nat) : priority a i = tailWeight a t*(1/((i : Q)+1))+1*correct (lowCorrection a t) t i := by
    rw [priority_expansion lo hi]; grind
  rw [bin_congr q _ _ _ _ (fun i _ => ex i),bin_linear,reciprocal_binomial q hq]
  unfold correct; rw [bin_total]
  have elem (j : Nat) : binomial q k (fun i => lowCorrection a t j*atom j i) 0 =
      (1-q)^k*(lowCorrection a t j*binFactor k q j) := by
    have linear := bin_linear q (lowCorrection a t j) 0 k (atom j) (fun _ => 0) 0
    simp only [Rat.zero_mul,Rat.add_zero] at linear
    have pr := pmf_factor hu k j; unfold pmf at pr; rw [linear,pr]; grind
  simp only [elem]
  have fac := total_linear (List.range t) ((1-q)^k) 0 (fun j => lowCorrection a t j*binFactor k q j) (fun _ => 0)
  simp only [Rat.zero_mul,Rat.add_zero] at fac
  rw [fac,Rat.pow_succ]; unfold weightValue correctionSlope; grind
end CrossingVariants
