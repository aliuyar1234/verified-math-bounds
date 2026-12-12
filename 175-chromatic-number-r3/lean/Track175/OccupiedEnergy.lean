module

public import Track175.Isotropic
public import Track175.FullSums
public import Track175.FieldMean

@[expose] public section

noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Legendre
open scoped RealInnerProductSpace
set_option maxHeartbeats 550000
variable {A : Set Torus} {p : ℝ}

def Q (p : ℝ) (A : Set Torus) := angular (triple p A)

theorem proj_total (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l m : ℕ) :
    E A (proj A p r l * proj A p s m) =
      if l = m then fullEnergy p A r s m else 0 := by
  have he : pairField p A 1 = total p A := by
    funext u v
    rw [pairField,one_mul,pair hA hd,total,norm_sub_rev]
  have hi : Isotropic (pairField p A 1) := he.symm ▸ total_iso hA hd p
  have hh := proj_gram hA p r s l m (w := 1) (Field.const _) hi
  rwa [one_mul,he,full_energy hA hd] at hh

theorem proj_occupied (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l m : ℕ) :
    E A (X A p 0 * (proj A p r l * proj A p s m)) =
      if l = m then Q p A r s m else 0 :=
  proj_gram hA p r s l m (good hA p 0).field (triple_iso hA hd p)

theorem proj_vacant (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l : ℕ) :
    E A (vacancy A p * (proj A p r l * proj A p s l)) =
      fullEnergy p A r s l - Q p A r s l := by
  have hh : Field (proj A p r l * proj A p s l) := (proj_field hA p r l).mul (proj_field hA p s l)
  have he : Field (X A p 0 * (proj A p r l * proj A p s l)) := (good hA p 0).field.mul hh
  rw [vacancy,sub_mul,one_mul,E_sub A hh he,proj_total hA hd,proj_occupied hA hd]
  simp

theorem proj_single (hA : MeasurableSet A) (hd : 0 < density A) (p r : ℝ) (l : ℕ) :
    E A (X A p (r • axis) * proj A p r l) = fullEnergy p A r r l := by
  rw [proj_avg hA _ _ _ (good hA p _).field]
  have he (g : Group3) : E A (X A p (r • axis) * X A p (r • north g)) =
      total p A (r • axis) (r • north g) := by
    rw [pair hA hd,total,norm_sub_rev]
  simp_rw [he]
  rw [average_degree (total_iso hA hd p) r r l axis norm_axis,full_energy hA hd,
    real_inner_self_eq_norm_sq,norm_axis,one_pow,endpoint (by norm_num),one_pow,mul_one]

theorem proj_triple (hA : MeasurableSet A) (hd : 0 < density A) (p r s : ℝ) (l : ℕ)
    (x : Space) (hx : ‖x‖ = 1) :
    E A ((X A p 0 * X A p (r • x)) * proj A p s l) =
      Q p A r s l * P ⟪axis,x⟫ l := by
  have hh : Field (X A p 0 * X A p (r • x)) := ((good hA _ _).mul (good hA _ _)).field
  rw [proj_avg hA _ _ _ hh]
  simp_rw [mul_assoc (X A p 0)]
  exact average_degree (triple_iso hA hd p) r s l x hx

theorem unit_proj (hg : HasGap p A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r-1| < ε → ∀ l, X A p 0 * proj A p r l = 0 := by
  obtain ⟨ε,hε,he⟩ := hg
  refine ⟨min ε 1,lt_min hε one_pos,?_⟩
  intro r hr l
  obtain ⟨hr',hr''⟩ := lt_min_iff.mp hr
  have hp : 0 < r := by linarith [(abs_lt.mp hr'').1]
  funext u
  rw [Pi.mul_apply,proj,← integral_const_mul,Pi.zero_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with g
  have hn : |‖action u.1 (r • north g)‖ - 1| < ε := by
    rwa [LinearIsometryEquiv.norm_map,norm_smul,north_unit,Real.norm_eq_abs,abs_of_pos hp,mul_one]
  by_cases hu : u.2 ∈ A
  · have h := he u.2 hu _ hn
    simp only [Y,X,ite_eq_right h,mul_zero,Pi.zero_apply]
  · simp [X,map_zero,wrap_zero,hu]

end Track175.Occupation
