module

public import Track175.FullEnergy

@[expose] public section

noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Legendre Bessel
set_option maxHeartbeats 1500000
variable {A : Set Torus}

def dualSeries (p : ℝ) (A : Set Torus) (r s : ℝ) (n : Mode) (l : ℕ) :=
  weight A n * kernel (r*radius p n) (s*radius p n) l

theorem dual_diag_nn (p : ℝ) (A : Set Torus) (r : ℝ) (n : Mode) (l : ℕ) :
    0 ≤ dualSeries p A r r n l := by
  rw [dualSeries,kernel,mul_assoc (2*l+1:ℝ),← sq]
  exact mul_nonneg (weight_nonneg _ _) (by positivity)

theorem diag_mode (p : ℝ) (A : Set Torus) (r : ℝ) (n : Mode) :
    HasSum (dualSeries p A r r n) (weight A n) := by
  have hh := (diagonal_sum (r*radius p n)).mul_left (weight A n)
  rw [mul_one] at hh
  exact hh

theorem diag_pair_sum (hA : MeasurableSet A) (hd : 0 < density A) (p r : ℝ) :
    Summable (Function.uncurry (dualSeries p A r r)) := by
  refine (summable_prod_of_nonneg (fun z => dual_diag_nn _ _ _ z.1 z.2)).mpr
    ⟨fun n => (diag_mode p A r n).summable, ?_⟩
  simpa only [Function.uncurry,fun n => (diag_mode p A r n).tsum_eq] using
    (weight_sum hA hd).summable

theorem full_diag_sum (hA : MeasurableSet A) (hd : 0 < density A) (p r : ℝ) :
    HasSum (fullEnergy p A r r) 1 := by
  have hh := diag_pair_sum hA hd p r
  have he := hh.tsum_comm
  simp_rw [fun n => (diag_mode p A r n).tsum_eq] at he
  rw [(weight_sum hA hd).tsum_eq] at he
  exact he.symm ▸ hh.prod_symm.prod.hasSum

theorem dual_bound (p : ℝ) (A : Set Torus) (r s : ℝ) (n : Mode) (l : ℕ) :
    |dualSeries p A r s n l| ≤ dualSeries p A r r n l + dualSeries p A s s n l := by
  unfold dualSeries kernel
  rw [← mul_add,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
  rw [mul_assoc,mul_assoc,mul_assoc,← mul_add,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ 2*l+1 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (j l (r*radius p n) - j l (s*radius p n)),
    sq_nonneg (j l (r*radius p n) + j l (s*radius p n))]

theorem dual_sum (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) :
    Summable (Function.uncurry (dualSeries p A r s)) := by
  refine Summable.of_norm_bounded
    ((diag_pair_sum hA hd p r).add (diag_pair_sum hA hd p s)) ?_
  intro z
  rw [Real.norm_eq_abs]
  exact dual_bound _ _ _ _ z.1 z.2

theorem full_parity (hA : MeasurableSet A) (hd : 0 < density A) (p r s e o : ℝ) :
    HasSum (fun l => (if l%2 = 0 then e else o) * fullEnergy p A r s l)
      ((e+o)/2 * radial p A (r-s) + (e-o)/2 * radial p A (r+s)) := by
  let c (l : ℕ) := if l%2 = 0 then e else o
  let f (n : Mode) (l : ℕ) := c l * dualSeries p A r s n l
  have hf : Summable (Function.uncurry f) := by
    refine Summable.of_norm_bounded
      ((dual_sum hA hd p r s).norm.mul_left (|e|+|o|)) ?_
    rintro ⟨n,l⟩
    change ‖c l * dualSeries p A r s n l‖ ≤ (|e|+|o|)*‖dualSeries p A r s n l‖
    rw [norm_mul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold c
    split <;> simp [abs_nonneg]
  have he (n : Mode) : (∑' l, f n l) =
      (e+o)/2 * (weight A n * sinc (radius p n * (r-s))) +
      (e-o)/2 * (weight A n * sinc (radius p n * (r+s))) := by
    have hu := ((parity_sum (r*radius p n) (s*radius p n) e o).mul_left (weight A n))
    rw [show radius p n * (r-s) = r*radius p n - s*radius p n by ring,
      show radius p n * (r+s) = r*radius p n + s*radius p n by ring]
    have hv : (∑' l, f n l) = _ := (hu.congr_fun (fun l => show
        f n l = weight A n * (c l * kernel (r*radius p n) (s*radius p n) l) from
      mul_left_comm _ _ _)).tsum_eq
    rw [hv]
    ring
  have hs (d : ℝ) : Summable (fun n => weight A n * sinc (radius p n * d)) := by
    refine Summable.of_norm_bounded (weight_sum hA hd).summable ?_
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (abs_sinc_le_one _)
  have ht := hf.tsum_comm
  simp_rw [he] at ht
  rw [Summable.tsum_add ((hs _).mul_left _) ((hs _).mul_left _),tsum_mul_left,tsum_mul_left] at ht
  have hh : HasSum (fun l => ∑' n, f n l)
      ((e+o)/2 * radial p A (r-s) + (e-o)/2 * radial p A (r+s)) := by
    rw [radial,radial,← ht]
    exact hf.prod_symm.prod.hasSum
  refine hh.congr_fun fun l => ?_
  simp only [f,tsum_mul_left,fullEnergy,dualSeries,c]

end Track175.Occupation
