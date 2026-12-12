module

public import Track175.Interval.Node

@[expose] public section

namespace Track175.Interval.Grid
open Words Exact Record Bessel Real
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem slope_neg (l : ℕ) (x : ℝ) :
    Bessel.slope l (-x) = (-1:ℝ)^l * Bessel.slope l x := by
  cases l with
  | zero => simp [Bessel.slope]
  | succ l =>
    rw [Bessel.slope,Bessel.slope,z_succ,z_succ,j_neg,j_neg,pow_succ]
    ring

theorem sample_even (t : ℝ) : witness (-t) = witness t := by
  have he (l : ℕ) : ((-1:ℝ)^l)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have ha (a : Atom) : a.eval (-t) = a.eval t := by
    cases a with
    | scalar d => simp [Atom.eval,neg_div]
    | pair l r s =>
      simp only [Atom.eval,mul_neg,neg_div,j_neg]
      rw [mul_mul_mul_comm,← sq,he,one_mul]
    | mixed l r =>
      simp only [Atom.eval,mul_neg,neg_div,j_neg,slope_neg]
      rw [mul_mul_mul_comm,← sq,he,one_mul]
    | square l => rw [Atom.eval,Atom.eval,slope_neg,mul_pow,he,one_mul]
  have hv : valueOf (-t) = valueOf t := by funext q; rw [valueOf,valueOf,ha]
  rw [witness,witness,cos_neg,sum_value,sum_value,hv]

def assemble : List ℤ → ℕ
  | [] => 0
  | z::zs => z.toNat + B*assemble zs

def clean (z : ℤ) := decide (0 ≤ z ∧ z ≤ 2^50)

theorem assemble_correct {zs : List ℤ} (h : zs.all clean) :
    assemble zs < B^zs.length ∧ ∀ i (hi : i < zs.length),
      (digit (assemble zs) i:ℤ) = zs[i] ∧ digit (assemble zs) i ≤ 2^50 := by
  induction zs with
  | nil => simp [assemble]
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hl,hd⟩ := ih h.2
    have hz : 0 ≤ z ∧ z ≤ 2^50 := of_decide_eq_true h.1
    have ht : z.toNat < B := by unfold B; omega
    constructor
    · rw [List.length_cons,assemble,pow_succ']
      have := Nat.mul_le_mul_left B hl
      rw [Nat.mul_succ] at this
      omega
    intro i hi
    cases i with
    | zero =>
      simp only [assemble,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ht,List.getElem_cons_zero]
      omega
    | succ i =>
      rw [assemble,show z.toNat+B*assemble zs = z.toNat+B^1*assemble zs by rw [pow_one],
        List.getElem_cons_succ,add_comm i 1,digit_shift (by simpa using ht)]
      exact hd i (by simpa using hi)

structure Block (k n y : ℕ) : Prop where
  fits : y < B^n
  bound : ∀ i < n, digit y i ≤ 2^50
  close : ∀ i < n, |witness (((k+i:ℕ):ℝ)/2) - digit y i| ≤ 310000

theorem of_batch {k n : ℕ} {zs : List ℤ} (h : Batch k zs)
    (ht : zs.length = n ∧ zs.all clean) : Block k n (assemble zs) := by
  obtain ⟨rfl,hc⟩ := ht
  obtain ⟨hb,hd⟩ := assemble_correct hc
  refine ⟨hb,fun i hi => (hd i hi).2,?_⟩
  intro i hi
  have he : (digit (assemble zs) i:ℝ) = zs[i] := by exact_mod_cast (hd i hi).1
  rw [he]
  exact batch_valid h hi

theorem join {k p q y z : ℕ} (a : Block k p y) (b : Block (k+p) q z) :
    Block k (p+q) (y+B^p*z) := by
  constructor
  · rw [pow_add]
    have := Nat.mul_le_mul_left (B^p) b.fits
    rw [Nat.mul_succ] at this
    have := a.fits
    omega
  · intro i hi
    by_cases h : i < p
    · rw [digit_low h]; exact a.bound i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [digit_shift a.fits]
    exact b.bound _ (by omega)
  · intro i hi
    by_cases h : i < p
    · rw [digit_low h]; exact a.close i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [digit_shift a.fits,← add_assoc k]
    exact b.close _ (by omega)

end Track175.Interval.Grid
