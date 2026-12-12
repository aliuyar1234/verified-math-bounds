module

public import Track175.OccupiedEnergy

@[expose] public section

/-! Reconstruction for every prescribed angle, including both endpoints.
The full diagonal Parseval identity controls the squared error of the
finite sums, even after restriction to the occupied centers. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Legendre Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 550000
variable {A : Set Torus} {p : ℝ}

theorem E_mul_sum {f : Sample → ℝ} (A : Set Torus) (hf : Field f)
    {v : ℕ → Sample → ℝ} (s : Finset ℕ) (h : ∀ i, Field (v i)) :
    E A (f * ∑ i ∈ s, v i) = ∑ i ∈ s, E A (f * v i) := by
  rw [Finset.mul_sum]
  exact E_sum _ _ (v := fun i => f * v i) (fun i => hf.mul (h i))

theorem E_mul_sub {f g h : Sample → ℝ} (A : Set Torus) (hf : Field f)
    (hg : Field g) (hh : Field h) : E A (f * (g-h)) = E A (f*g) - E A (f*h) := by
  rw [mul_sub]
  exact E_sub A (f := f*g) (g := f*h) (hf.mul hg) (hf.mul hh)

theorem E_X_sq (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    E A (X A p u * X A p u) = 1 := by
  rw [show X A p u * X A p u = X A p u from by funext s; simp [X]]
  exact single hA hd p u

def missing (A : Set Torus) (p s : ℝ) (I : Finset ℕ) :=
  X A p (s • axis) - ∑ l ∈ I, proj A p s l

theorem missing_sq (hA : MeasurableSet A) (hd : 0 < density A) (p s : ℝ) (I : Finset ℕ) :
    E A (missing A p s I * missing A p s I) = 1 - ∑ l ∈ I, fullEnergy p A s s l := by
  let x := X A p (s • axis)
  let z := ∑ l ∈ I, proj A p s l
  have hx : Field x := (good hA _ _).field
  have hz : Field z := Field.sum I (proj_field hA p s)
  have he : Field (x-z) := hx.sub hz
  have hxz : E A (x*z) = ∑ l ∈ I, fullEnergy p A s s l := by
    unfold z x
    rw [E_mul_sum A hx I (proj_field hA p s)]
    exact Finset.sum_congr rfl fun l _ => proj_single hA hd p s l
  have hzz : E A (z*z) = ∑ l ∈ I, fullEnergy p A s s l := by
    rw [show z = ∑ l ∈ I, proj A p s l from rfl, E_mul_sum A hz I (proj_field hA p s)]
    apply Finset.sum_congr rfl
    intro l hl
    rw [mul_comm,E_mul_sum A (proj_field hA p s l) I (proj_field hA p s)]
    simp only [proj_total hA hd]
    rw [Finset.sum_ite_eq,ite_eq_left hl]
  change E A ((x-z)*(x-z)) = _
  rw [E_mul_sub A he hx hz, mul_comm (x-z) x,mul_comm (x-z) z,
    E_mul_sub A hx hx hz,E_mul_sub A hz hx hz,mul_comm z x,hxz,hzz,sub_self,sub_zero]
  rw [show E A (x*x) = 1 from E_X_sq hA hd p _]

theorem test_error (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ)
    {x : Space} (hx : ‖x‖ = 1) (I : Finset ℕ) :
    (triple p A (r • x) (s • axis) - ∑ l ∈ I, Q p A r s l * P ⟪axis,x⟫ l)^2 ≤
      1 - ∑ l ∈ I, fullEnergy p A s s l := by
  let f := X A p 0 * X A p (r • x)
  have hf : Good f := (good hA _ _).mul (good hA _ _)
  have hu : E A (f*f) ≤ 1 := by
    rw [← single hA hd p 0]
    apply E_mono (hf.mul hf) (good hA _ _)
    intro w
    simp only [f,Pi.mul_apply,X]
    split_ifs <;> norm_num
  have hm : Field (missing A p s I) :=
    (good hA _ _).field.sub (Field.sum I (proj_field hA p s))
  have he := E_bessel A hm hf.field hu
  rw [missing_sq hA hd] at he
  have hk : E A (f * missing A p s I) = triple p A (r • x) (s • axis) -
      ∑ l ∈ I, Q p A r s l * P ⟪axis,x⟫ l := by
    rw [missing,E_mul_sub A hf.field (good hA _ _).field (Field.sum I (proj_field hA p s)),
      E_mul_sum A hf.field I (proj_field hA p s)]
    congr 1
    · simp only [f,triple,joint,mul_assoc]
    · exact Finset.sum_congr rfl fun l _ => proj_triple hA hd p r s l x hx
  rwa [hk] at he

theorem occupied_series (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ)
    {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    HasSum (fun l => Q p A r s l * P ⟪x,y⟫ l) (triple p A (r • x) (s • y)) := by
  let z := dir ⟪x,y⟫ (transv ⟪x,y⟫)
  have hz : ‖z‖ = 1 := dir_unit (transv_sq (unit_dot hx hy))
  have he : ⟪axis,z⟫ = ⟪x,y⟫ := dir_dot _ _
  obtain ⟨f,_,hf⟩ := triple_iso hA hd p r s
  rw [hf x y hx hy, ← he,real_inner_comm z axis,← hf z axis hz norm_axis,real_inner_comm axis z]
  let a := triple p A (r • z) (s • axis)
  let H := fun I : Finset ℕ => ∑ l ∈ I, Q p A r s l * P ⟪axis,z⟫ l
  have hh : Tendsto (fun I : Finset ℕ => 1 - ∑ l ∈ I, fullEnergy p A s s l)
      atTop (𝓝 0) := by
    have hu : Tendsto (fun I : Finset ℕ => ∑ l ∈ I, fullEnergy p A s s l) atTop (𝓝 1) :=
      full_diag_sum hA hd p s
    simpa only [sub_self] using hu.const_sub 1
  have hl : Tendsto (fun I => (a-H I)^2) atTop (𝓝 0) :=
    squeeze_zero (fun I => sq_nonneg _) (test_error hA hd p r s hz) hh
  change Tendsto H atTop (𝓝 a)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs,abs_sub_comm a]
    using hl.sqrt

theorem occupied_diagonal (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : HasSum (Q p A r r) (radial p A r) := by
  have he := occupied_series hA hd p r r norm_axis norm_axis
  rw [occupied_diag hA hd,norm_smul,norm_axis,Real.norm_eq_abs,abs_of_nonneg hr,mul_one] at he
  simpa only [real_inner_self_eq_norm_sq,norm_axis,one_pow,endpoint (by norm_num : |(1:ℝ)| = 1),
    mul_one] using he

end Track175.Occupation
