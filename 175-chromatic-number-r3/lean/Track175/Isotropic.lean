module

public import Track175.ProjectionField

@[expose] public section

noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Legendre
open scoped RealInnerProductSpace
set_option maxHeartbeats 550000

def Isotropic (K : Space → Space → ℝ) : Prop :=
  ∀ r s : ℝ, ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ x y : Space, ‖x‖ = 1 → ‖y‖ = 1 → K (r • x) (s • y) = f ⟪x,y⟫

theorem isotropic_of_congr {K : Space → Space → ℝ}
    (hc : ∀ u, Continuous (K u))
    (he : ∀ a b c d : Space, ‖a‖ = ‖c‖ → ‖b‖ = ‖d‖ →
      ‖a-b‖ = ‖c-d‖ → K a b = K c d) : Isotropic K := by
  intro r s
  refine ⟨fun t => K (r • axis) (s • dir t (transv t)),?_,?_⟩
  · apply (hc _).comp
    unfold dir transv
    fun_prop
  intro x y hx hy
  have ht := dir_unit (transv_sq (unit_dot hx hy))
  apply he
  · rw [norm_smul,norm_smul,norm_axis,hx]
  · rw [norm_smul,norm_smul,hy,ht]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real]
  simp only [norm_smul,hx,hy,norm_axis,ht,real_inner_smul_left,real_inner_smul_right,dir_dot]

variable {A : Set Torus} {p : ℝ}

theorem triple_iso (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    Isotropic (triple p A) :=
  isotropic_of_congr (continuous_triple hA hd p)
    (fun _ _ _ _ hx hy hw => triple_congr hA p hx hy hw)

theorem total_iso (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    Isotropic (total p A) :=
  isotropic_of_congr (fun _ => (continuous_radial hA hd p).comp
    (continuous_const.sub continuous_id).norm) (fun _ _ _ _ _ _ h => by rw [total,total,h])

theorem average_degree {K : Space → Space → ℝ} (hK : Isotropic K) (r s : ℝ) (l : ℕ)
    (x : Space) (hx : ‖x‖ = 1) :
    (∫ g, zonal l g * K (r • x) (s • north g) ∂law) =
      angular K r s l * P ⟪axis,x⟫ l := by
  obtain ⟨f,hf,he⟩ := hK r s
  have hs := funk_hecke hf l hx norm_axis
  rw [corr_comm,real_inner_comm axis x] at hs
  have h (g : Group3) := he x (north g) hx (north_unit _)
  have h' (g : Group3) : K (r • axis) (s • north g) = f (height g) :=
    he axis _ norm_axis (north_unit _)
  rw [angular]
  simp_rw [h,h',zonal,mul_assoc (2*l+1:ℝ),integral_const_mul]
  exact congrArg (fun z : ℝ => (2*l+1:ℝ)*z) hs

theorem two_averages {K : Space → Space → ℝ} (hK : Isotropic K) (r s : ℝ) (l m : ℕ) :
    (∫ g, zonal l g * (∫ h, zonal m h * K (r • north g) (s • north h) ∂law) ∂law) =
      (if l = m then angular K r s m else 0) := by
  have hh (g : Group3) :
      (∫ h, zonal m h * K (r • north g) (s • north h) ∂law) =
        angular K r s m * P (height g) m :=
    average_degree hK r s m _ (north_unit g)
  have he : (∫ g, zonal l g * P (height g) m ∂law) = if l = m then (1:ℝ) else 0 := by
    simp only [zonal,mul_assoc,integral_const_mul]
    exact coeff_leg m l
  simp_rw [hh,mul_left_comm (zonal l _) (angular K r s m),integral_const_mul,he]
  split <;> simp

def pairField (p : ℝ) (A : Set Torus) (w : Sample → ℝ) (u v : Space) :=
  E A (w * (X A p u * X A p v))

theorem proj_gram (hA : MeasurableSet A) (p r s : ℝ) (l m : ℕ) {w : Sample → ℝ}
    (hw : Field w) (hK : Isotropic (pairField p A w)) :
    E A (w * (proj A p r l * proj A p s m)) =
      (if l = m then angular (pairField p A w) r s m else 0) := by
  rw [← two_averages hK, mul_comm (proj A p r l),← mul_assoc,
    proj_avg (f := w * proj A p s m) hA p r l (hw.mul (proj_field hA p s m))]
  apply integral_congr_ae
  filter_upwards with g
  rw [mul_right_comm w (proj A p s m),proj_avg (f := w * X A p (r • north g)) hA p s m (hw.mul (good hA _ _).field)]
  simp only [pairField,mul_assoc]

end Track175.Occupation
