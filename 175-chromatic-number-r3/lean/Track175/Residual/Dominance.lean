module

public import Track175.Residual.Bill

@[expose] public section

/-! Weighted symmetric diagonal dominance, including two contributions
when both indices of an angular term coincide. -/
noncomputable section
namespace Track175.Words
open Elimination
set_option maxHeartbeats 1400000

theorem rowWeight_pos (l i : ℕ) : 0 < (rowWeight l i:ℝ) := by
  unfold rowWeight
  split
  · norm_num
  · exact_mod_cast wt_pos i

theorem weighted_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b t : ℝ) :
    -(2*t*a*b) ≤ v*|t| *(a^2/u) + u*|t| *(b^2/v) := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  have he : u*v*(v*|t| *(a^2/u) + u*|t| *(b^2/v)) =
      |t| *((v*a)^2+(u*b)^2) := by field_simp
  rw [he]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_nonneg h (sq_nonneg (v*a+u*b))]
  · rw [abs_of_nonpos h]
    linarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (v*a-u*b))]

def factor (l : ℕ) (x : Vector) (i : ℕ) := x i ^ 2 / rowWeight l i

theorem payment {c : Entry} (h : c.Valid) (l : ℕ) (x : Vector) :
    -(2*c.discrepancy l*x c.i*x c.j) ≤ ∑ k ∈ Finset.range 18, pay l k c * factor l x k := by
  have hc := h.2
  rw [Entry.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi,hj⟩,_⟩ := hc
  have hf (k : ℕ) : pay l k c * factor l x k =
      (if k = c.i then (rowWeight l c.j:ℝ)*|c.discrepancy l| *factor l x k else 0) +
      (if k = c.j then (rowWeight l c.i:ℝ)*|c.discrepancy l| *factor l x k else 0) := by
    unfold pay rowWeight incident
    rw [Int.cast_add, add_mul, add_mul]
    congr 1 <;> split <;> simp
  simp_rw [hf]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr hi), ite_eq_left (Finset.mem_range.mpr hj)]
  exact weighted_pair (rowWeight_pos l c.i) (rowWeight_pos l c.j) _ _ _

def adjustment (l : ℕ) (x : Vector) (c : Entry) := 2*c.discrepancy l*x c.i*x c.j

theorem payment_sum {es : List Entry} (h : ∀ c ∈ es, c.Valid) (l : ℕ) (x : Vector) :
    -(es.map (adjustment l x)).sum ≤
      ∑ k ∈ Finset.range 18, (es.map (pay l k)).sum * factor l x k := by
  induction es with
  | nil => simp
  | cons c cs ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.map_cons, List.sum_cons, neg_add, add_mul, Finset.sum_add_distrib]
    exact add_le_add (payment h.1 l x) (ih h.2)

theorem dominance {es : List Entry} (h : ∀ c ∈ es, c.Valid)
    (hp : ∀ k < 18, passes k es) (l : ℕ) (x : Vector) :
    0 ≤ (∑ k ∈ Finset.range 18, (rowBudget l k:ℝ) * x k^2) +
      (es.map (adjustment l x)).sum := by
  rw [← neg_le_iff_add_nonneg]
  refine (payment_sum h l x).trans (Finset.sum_le_sum ?_)
  intro k hk
  have he := paid h (hp k (Finset.mem_range.mp hk)) l
  have hw := rowWeight_pos l k
  unfold factor
  exact (mul_le_mul_of_nonneg_right he (div_nonneg (sq_nonneg _) hw.le)).trans_eq (by field_simp)

end Track175.Words
