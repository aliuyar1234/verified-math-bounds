module

public import Track175.Interval.Homogeneous
public import Track175.Interval.RowBound
public import Track175.Interval.Window

@[expose] public section

noncomputable section
namespace Track175.Interval.Grid
open Record Finset Polynomial
set_option maxHeartbeats 600000

def coord (k a : ℕ) : ℝ[X] := C 4*(X-C (k/2:ℝ)) - C (a:ℝ)
def value (t : Table) (k j : ℕ) := ∑ i ∈ range 96, (at2 t j i:ℝ) * here k i
def reconstruction (t : Table) (k a : ℕ) :=
  ∑ j ∈ range 96, C (value t k j / D) *
    (coord k a ^ j * (1 - coord k a) ^ (95-j))

theorem D_pos : (0:ℝ) < D := by
  exact_mod_cast (show (0:ℤ) < D by decide +kernel)

theorem low_degree (t : Table) (k a : ℕ) :
    (reconstruction t k a).natDegree ≤ 95 := by
  have hc : (coord k a).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hc' : (1-coord k a).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) hc)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_pow,natDegree_pow]
  have := mem_range.mp hj
  exact (Nat.add_le_add (Nat.mul_le_mul_left j hc) (Nat.mul_le_mul_left (95-j) hc')).trans
    (by omega)

theorem evaluate (t : Table) (k a : ℕ) (x : ℝ) :
    (reconstruction t k a).eval x * D =
      ∑ j ∈ range 96, value t k j * mon 95 j ((coord k a).eval x) := by
  rw [reconstruction,eval_finsetSum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_one,mon]
  have := D_pos
  field_simp

theorem weighted (t : Table) (k : ℕ) (u : ℝ) :
    (∑ j ∈ range 96, value t k j * mon 95 j u) =
    ∑ i ∈ range 96, basis t i u * here k i := by
  simp only [basis,value,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem loc_eq (k a : ℕ) (i : Fin (48+48)) :
    (coord k a).eval (nodes (k/2) 48 i) = loc a i.val := by
  simp only [coord,nodes,eval_sub,eval_mul,eval_C,eval_X,loc]
  push_cast
  ring

theorem here_eq (k : ℕ) (i : Fin (48+48)) :
    here k i.val = witness (nodes (k/2) 48 i) := by
  unfold here nodes
  congr 1
  push_cast
  ring

theorem reconstruct {t : Table} {a y : ℕ} (h : Verified t a y) (k : ℕ) :
    reconstruction t k a = poly (nodes (k/2) 48) witness := by
  apply Lagrange.eq_interpolate_of_eval_eq _ (nodes_injective _ _).injOn
  · rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (low_degree _ _ _)))
      (by norm_num)
  intro i _
  apply mul_right_cancel₀ D_pos.ne'
  rw [evaluate,loc_eq,weighted,basis_value h (show i.val < 96 from i.isLt),here_eq,mul_comm]

theorem quarter {t : Table} {a y k : ℕ} (h : Verified t a y) (hy : Accurate y)
    (hk : k < 27200) {x : ℝ} (hx : k/2 ≤ x) (hx' : x ≤ k/2+1/2)
    (hu : 0 ≤ 4*(x-k/2)-a) (hv : 4*(x-k/2)-a ≤ 1) :
    0 ≤ witness x := by
  have hh := intercept _ hx hx'
  rw [← reconstruct h k,abs_le] at hh
  suffices hc : 75000 ≤ (reconstruction t k a).eval x by linarith
  apply le_of_mul_le_mul_right _ D_pos
  rw [evaluate,← normalization ((coord k a).eval x),mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (row_bound hy hk (h.rows _ hj') (h.minimum _ hj'))
  simp only [mon,coord,eval_sub,eval_mul,eval_C,eval_X]
  exact mul_nonneg (pow_nonneg hu _) (pow_nonneg (sub_nonneg.mpr hv) _)

end Track175.Interval.Grid
