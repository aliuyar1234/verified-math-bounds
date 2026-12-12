module

public import Track175.Interval.DegreeTotal
public import Track175.Interval.DegreeError
public import Track175.Interval.ScalarError
public import Track175.Interval.Batch

@[expose] public section

namespace Track175.Interval.Exact
open ScalarBook Record
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem node_algebra {k z v g a b u w : ℝ} (hk : 0 < k)
    (hq : |((48250630394-z)*(T:ℝ)^2 + 3136164011*v*2^40 + b*(T:ℝ)^2)*k +
      u*2^7| ≤ 1000*k*(T:ℝ)^2)
    (hc : |v - U*g| ≤ 96000)
    (hs : |u - a*(k*2^119)| ≤ k*2^119)
    (hw : |b-w| ≤ 300000) :
    |48250630394 + 3136164011*g + (a+w) - z| ≤ 310000 := by
  have hc' := mul_le_mul_of_nonneg_right hc hk.le
  have hw' := mul_le_mul_of_nonneg_right hw hk.le
  rw [← abs_of_pos hk,← abs_mul,abs_le,abs_of_pos hk] at hc' hw'
  rw [abs_le] at hs hq
  norm_num [T,U] at hc' hq
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hk <;> linarith only [hc',hw',hs,hq,hk]

theorem node_valid {k s c y : ℕ} {z : ℤ} (h : pass matrices scalarCode k s c y z) :
    |witness (k/2) - z| ≤ 310000 := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,testValue] at h
  obtain ⟨⟨⟨⟨hp,hk⟩,ht⟩,hy⟩,hv⟩ := h
  have he : |((48250630394-(z:ℝ))*(T:ℝ)^2 + 3136164011*(coord c 1000:ℝ)*2^40 +
      (total y matrices:ℝ))*k + (mid (scalarCode * sg s 3001) 3000:ℝ)*2^7| ≤
      1000*k*(T:ℝ)^2 := by
    unfold coord
    exact_mod_cast hv
  rw [total_real hy] at he
  rw [witness,sum_value,split_chunks]
  exact node_algebra (by exact_mod_cast hp : (0:ℝ) < k) he (cos_error hk ht)
    (scalar_error hp hk ht) (shell_error hp hk ht hy)

theorem batch_valid {k : ℕ} {zs : List ℤ} (h : Batch k zs) {i : ℕ} (hi : i < zs.length) :
    |witness (((k+i:ℕ):ℝ)/2) - (zs[i]:ℝ)| ≤ 310000 := by
  obtain ⟨ys,hy⟩ := h
  induction zs generalizing ys k i with
  | nil => simp at hi
  | cons z zs ih =>
    cases ys with
    | nil => simp [matchesAt] at hy
    | cons x ys =>
      obtain ⟨s,c,y⟩ := x
      simp only [matchesAt,Bool.and_eq_true] at hy
      cases i with
      | zero => exact node_valid hy.1
      | succ i =>
        rw [show k+(i+1) = k+1+i by omega,List.getElem_cons_succ]
        exact ih (by simpa using hi) ys hy.2

end Track175.Interval.Exact
