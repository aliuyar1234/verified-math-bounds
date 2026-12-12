module

public import Track175.Residual.AngularTail

@[expose] public section

namespace Track175.Words
open Legendre
set_option maxHeartbeats 1300000

def endpointTerm (a b w : ℤ) (l : ℕ) :=
  if |a| = b then (if a = b ∨ l%2 = 0 then w else -w) else 0

def endpoints (r s : ℕ) (l : ℕ) : List Link → ℤ
  | [] => 0
  | q :: qs => endpointTerm (num r s q) (den r s) q.w l + endpoints r s l qs

def cost (r s : ℕ) : List Link → ℤ
  | [] => 0
  | q :: qs => (if |num r s q| = den r s then 0 else |q.w|) + cost r s qs

def tailCost : List Link → ℤ
  | [] => 0
  | q :: qs => |q.w| * (q.cap:ℤ)*2^64 + tailCost qs

noncomputable section

def contribution (a b w : ℤ) (l : ℕ) : ℝ :=
  (S:ℝ) * ((w:ℝ)*P ((a:ℝ)/b) l) - (S:ℝ) * endpointTerm a b w l

def angular (r s l : ℕ) : List Link → ℝ
  | [] => 0
  | q :: qs => (q.w:ℝ)*P ((num r s q:ℝ)/den r s) l + angular r s l qs

def interior (r s l : ℕ) (qs : List Link) :=
  (S:ℝ)*angular r s l qs - S*(endpoints r s l qs:ℝ)

theorem interior_cons (r s l : ℕ) (q : Link) (qs : List Link) :
    interior r s l (q::qs) = contribution (num r s q) (den r s) q.w l + interior r s l qs := by
  simp only [interior, angular, endpoints, contribution, Int.cast_add]
  ring

theorem at_end {a b : ℤ} (w : ℤ) (l : ℕ) (hb : 0 < b) (he : |a| = b) :
    contribution a b w l = 0 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hx : |(a:ℝ)/b| = 1 := by
    rw [abs_div, abs_of_pos hp, ← Int.cast_abs, he, div_self hp.ne']
  rw [contribution, endpoint hx, endpointTerm, ite_eq_left he]
  by_cases heq : a = b
  · rw [ite_eq_left (.inl heq), heq, div_self hp.ne', one_pow, mul_one, sub_self]
  · have hh : a = -b := by
      rcases le_total a 0 with h|h
      · rw [abs_of_nonpos h] at he; omega
      · rw [abs_of_nonneg h] at he; contradiction
    rw [hh, Int.cast_neg, neg_div, div_self hp.ne']
    by_cases h : l%2 = 0
    · simp [h]
    · have h' : -b ≠ b := by omega
      simp [show l%2 = 1 by omega, h']

structure Approx (l : ℕ) (z m : ℤ) (x : ℝ) : Prop where
  cert : ∃ v : ℤ, Slot l z v (m*2^108) ∧ |v| ≤ m*2^106 ∧ |(v:ℝ)-x| ≤ m*2^54

theorem Approx.zero (l : ℕ) : Approx l 0 0 0 := by
  refine ⟨0, ?_⟩
  simp [Slot]
  exact ⟨0, by simp⟩

theorem Approx.add {l : ℕ} {a b m n : ℤ} {x y : ℝ} (ha : Approx l a m x)
    (hb : Approx l b n y) : Approx l (a+b) (m+n) (x+y) := by
  obtain ⟨v,hv,h1,h2⟩ := ha.cert
  obtain ⟨w,hw,h3,h4⟩ := hb.cert
  refine ⟨v+w, ?_, ?_, ?_⟩
  · rw [add_mul]; exact hv.add hw
  · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add h1 h3)
  · rw [Int.cast_add, Int.cast_add, add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h2 h4)

theorem approx_one {a b : ℤ} (w : ℤ) {t y l : ℕ} (ht : arcCheck a b y t)
    (hl : l < N) : Approx l (if y = 0 then 0 else w * poly y) (if |a| = b then 0 else |w|)
      (contribution a b w l) := by
  rw [arcCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hb,hu,ha⟩,ht⟩ := ht
  rcases ha.eq_or_lt with he|ha
  · rw [ite_eq_left he,beq_iff_eq] at ht
    rw [ht, ite_eq_left rfl, ite_eq_left he, at_end w l hb he]; exact Approx.zero _
  · rw [ite_eq_right ha.ne, Bool.and_eq_true] at ht
    have hy : y ≠ 0 := by
      intro hz
      have hh := (test_parts ht.1).2.1
      rw [hz] at hh
      exact (by decide : center 0 0 ≠ S) hh
    rw [ite_eq_right hy, ite_eq_right ha.ne, contribution, endpointTerm, ite_eq_right ha.ne, Int.cast_zero,
      mul_zero, sub_zero]
    refine ⟨w * center y l, (poly_slot ht.1 hl).mul w, ?_, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (center_bound ht.1 hl) (abs_nonneg _)
    · rw [Int.cast_mul, mul_left_comm (S:ℝ), ← mul_sub, abs_mul, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (sequence_bound ht.1 ha hb hu hl) (abs_nonneg _)

theorem tail_one {a b : ℤ} (w : ℤ) {t y l : ℕ} (ht : arcCheck a b y t)
    (hl : 16383 ≤ l) : |contribution a b w l| ≤ ((|w| * (t:ℤ)*2^64:ℤ):ℝ) := by
  rw [arcCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hb,hu,ha⟩,ht⟩ := ht
  rcases ha.eq_or_lt with he|ha
  · rw [at_end w l hb he, abs_zero]; positivity
  · rw [ite_eq_right ha.ne, Bool.and_eq_true] at ht
    rw [contribution, endpointTerm, ite_eq_right ha.ne, Int.cast_zero, mul_zero, sub_zero,
      mul_left_comm (S:ℝ), abs_mul]
    push_cast
    rw [mul_assoc]
    have he := high_angle ha hb hu ht.1 ht.2 hl
    norm_num only [show (2:ℝ)^64 = 18446744073709551616 by norm_num] at he
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem Certified.low {r s l : ℕ} {qs : List Link} {z : ℤ} (h : Certified r s qs z)
    (hl : l < N) : Approx l z (cost r s qs) (interior r s l qs) := by
  obtain ⟨ys,hv,rfl⟩ := h
  induction qs generalizing ys with
  | nil => simpa [combine, cost, interior, angular, endpoints] using Approx.zero l
  | cons q qs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [verify, Bool.and_eq_true] at hv
      rw [combine, cost, interior_cons]
      exact (approx_one q.w hv.1 hl).add (ih ys hv.2)

theorem Certified.high {r s l : ℕ} {qs : List Link} {z : ℤ} (h : Certified r s qs z)
    (hl : 16383 ≤ l) : |interior r s l qs| ≤ (tailCost qs:ℝ) := by
  obtain ⟨ys,hv,rfl⟩ := h
  induction qs generalizing ys with
  | nil => simp [interior, angular, endpoints, tailCost]
  | cons q qs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [verify, Bool.and_eq_true] at hv
      rw [interior_cons, tailCost, Int.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (tail_one q.w hv.1 hl) (ih ys hv.2))

end
end Track175.Words
