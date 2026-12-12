module

public import Track175.OccupiedSeries

@[expose] public section

/-! Form the radial difference quotient at the empty unit shell first.
Its occupied part vanishes throughout the gap. Its full second moments
converge by bounded convergence over the actual Fourier weights. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Bessel Topology
set_option maxHeartbeats 650000

variable {A : Set Torus} {p : ℝ}

def diffField (A : Set Torus) (p : ℝ) (l : ℕ) (u : ℝ) (x : Sample) :=
  (proj A p u l x - proj A p 1 l x) / (u-1)

theorem diff_field (hA : MeasurableSet A) (p : ℝ) (l : ℕ) (u : ℝ) :
    Field (diffField A p l u) := by
  unfold diffField
  simpa only [div_eq_mul_inv] using
    ((proj_field hA p u l).sub (proj_field hA p 1 l)).mul (Field.const (u-1)⁻¹)

theorem diff_empty (hg : HasGap p A) (l : ℕ) :
    ∀ᶠ u in 𝓝[≠] (1:ℝ), X A p 0 * diffField A p l u = 0 := by
  obtain ⟨ε,hε,he⟩ := unit_proj hg
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1:ℝ) hε)] with u hu
  rw [Metric.mem_ball, Real.dist_eq] at hu
  have ha := he u hu l
  have hb := he 1 (by simpa using hε) l
  funext x
  have hh := congrFun ha x
  have hk := congrFun hb x
  simp only [Pi.mul_apply,Pi.zero_apply] at hh hk
  rw [Pi.mul_apply,diffField,← mul_div_assoc,mul_sub,hh,hk,sub_self,zero_div,Pi.zero_apply]

theorem full_diff (hA : MeasurableSet A) (p : ℝ) (l : ℕ) (u : ℝ)
    {f : Sample → ℝ} (hf : Field f) :
    E A (f * diffField A p l u) =
    (E A (f * proj A p u l) - E A (f * proj A p 1 l)) / (u-1) := by
  have he : f * diffField A p l u =
      fun x => (u-1)⁻¹ * (f * (proj A p u l - proj A p 1 l)) x := by
    funext x
    simp only [Pi.mul_apply,Pi.sub_apply,diffField,div_eq_mul_inv]
    ring
  rw [he,E_scale A _ (f * (proj A p u l - proj A p 1 l)),
    E_mul_sub A hf (proj_field hA _ _ _) (proj_field hA _ _ _),div_eq_mul_inv,mul_comm]

def momentKernel (A : Set Torus) (p : ℝ) (l : ℕ) (f g : ℝ → ℝ) (n : Mode) :=
  weight A n * ((2*l+1:ℝ) * f (radius p n) * g (radius p n))

def radialJ (l : ℕ) (r t : ℝ) := j l (r*t)

def radialD (l : ℕ) (u t : ℝ) := quotient l t u

theorem proj_sum (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) (r s : ℝ) :
    HasSum (momentKernel A p l (radialJ l r) (radialJ l s))
      (E A (proj A p r l * proj A p s l)) := by
  rw [proj_total hA hd,ite_eq_left rfl]
  exact (summable_energy hA hd p r s l).hasSum

theorem diff_sum (hA : MeasurableSet A) (p : ℝ) (l : ℕ) (u : ℝ)
    {f : Sample → ℝ} (hf : Field f) {g : ℝ → ℝ}
    (h : ∀ s, HasSum (momentKernel A p l g (radialJ l s)) (E A (f * proj A p s l))) :
    HasSum (momentKernel A p l g (radialD l u)) (E A (f * diffField A p l u)) := by
  rw [full_diff hA p l u hf]
  refine (((h u).sub (h 1)).div_const (u-1)).congr_fun fun n => ?_
  simp only [momentKernel,radialJ,radialD,quotient,one_mul]
  ring

theorem sum_cross (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) (u r : ℝ) :
    HasSum (momentKernel A p l (radialJ l r) (radialD l u))
      (E A (proj A p r l * diffField A p l u)) :=
  diff_sum hA p l u (proj_field hA p r l) (proj_sum hA hd p l r)

theorem sum_square (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) (u : ℝ) :
    HasSum (momentKernel A p l (radialD l u) (radialD l u))
      (E A (diffField A p l u * diffField A p l u)) := by
  apply diff_sum hA p l u (diff_field hA p l u)
  intro s
  rw [mul_comm]
  refine (sum_cross hA hd p l u s).congr_fun fun n => ?_
  unfold momentKernel
  ring

end Track175.Occupation
