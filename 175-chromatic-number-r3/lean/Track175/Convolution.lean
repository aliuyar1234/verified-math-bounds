module

public import Track175.ZonalPoly

@[expose] public section

noncomputable section
namespace Track175.Rotation
open Legendre MeasureTheory Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

instance law_right : Measure.IsMulRightInvariant law := by
  constructor
  intro g
  have : IsProbabilityMeasure (law.map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def meridian : Space := WithLp.toLp 2 ![0,1,0]

def dir (t b : ℝ) : Space := t • axis + b • meridian

theorem dir_dot (t b : ℝ) : ⟪axis,dir t b⟫ = t := by
  have he : ⟪axis,meridian⟫ = 0 := by
    have h := norm_sub_sq_real axis meridian
    simp [axis,meridian, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h ⊢
    linarith
  rw [dir,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_axis,he]
  ring

theorem dir_unit {t b : ℝ} (hb : b^2 = 1-t^2) : ‖dir t b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [dir,axis,meridian,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  linarith

def corr (f h : ℝ → ℝ) (x y : Space) :=
  ∫ g, f ⟪x,north g⟫ * h ⟪y,north g⟫ ∂law

theorem corr_congr (f h : ℝ → ℝ) {x y u v : Space} (hx : ‖x‖ = ‖u‖) (hy : ‖y‖ = ‖v‖)
    (hd : ⟪x,y⟫ = ⟪u,v⟫) : corr f h x y = corr f h u v := by
  have hl : ‖x-y‖ = ‖u-v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,hx,hy,hd]
  obtain ⟨k,rfl,rfl⟩ := same_triangle hx hy hl
  have he := integral_mul_right_eq_self (μ := law)
    (fun g => f ⟪action k x,north g⟫ * h ⟪action k y,north g⟫) k
  simpa only [corr,north,action_mul,LinearIsometryEquiv.inner_map_map] using he

theorem corr_comm (f h : ℝ → ℝ) (x y : Space) : corr f h x y = corr h f y x := by
  simp only [corr,mul_comm (f _)]

def conv (f h : ℝ → ℝ) (t : ℝ) := corr f h axis (dir t (transv t))

theorem conv_eq (f h : ℝ → ℝ) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    conv f h ⟪x,y⟫ = corr f h x y :=
  corr_congr _ _ (norm_axis.trans hx.symm)
    ((dir_unit (transv_sq (unit_dot hx hy))).trans hy.symm) (dir_dot _ _)

def leg (k : ℕ) := fun x => P x k

theorem leg_cont (k : ℕ) : Continuous (leg k) := continuous_P _

theorem conv_span {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) : Span n (conv f (leg n)) := by
  let z (g : Group3) := ⟪meridian,north g⟫
  let H (g : Group3) (t : ℝ) := f (height g) * evenP (height g) (z g) n t
  have hz : Continuous z := continuous_const.inner north_cont
  have hc : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H evenP
    have ht : Continuous transv := by unfold transv; fun_prop
    apply Continuous.mul (hf.comp (height_cont.comp continuous_fst))
    have hp : Continuous (fun p : Group3 × ℝ => p.2 * height p.1) :=
      continuous_snd.mul (height_cont.comp continuous_fst)
    have hq : Continuous (fun p : Group3 × ℝ => transv p.2 * z p.1) :=
      (ht.comp continuous_snd).mul (hz.comp continuous_fst)
    exact ((continuous_P n).comp (hp.add hq)).add ((continuous_P n).comp (hp.sub hq))
  apply (Span.scale (1/2) (Span.average hc (fun g =>
    Span.scale _ (circle_deg _ _ _).1))).eqv
  intro t ht
  have he : corr f (leg n) axis (dir t (-transv t)) = conv f (leg n) t := by
    apply corr_congr _ _ rfl
    · rw [dir_unit (by rw [neg_sq,transv_sq ht]),dir_unit (transv_sq ht)]
    · rw [dir_dot,dir_dot]
  have hi (b : ℝ) : Integrable (fun g => f ⟪axis,north g⟫ * leg n ⟪dir t b,north g⟫) law :=
    int_law ((hf.comp (continuous_const.inner north_cont)).mul
      ((leg_cont _).comp (continuous_const.inner north_cont)))
  have hb : (∫ g, H g t ∂law) =
      corr f (leg n) axis (dir t (transv t)) + corr f (leg n) axis (dir t (-transv t)) := by
    rw [corr,corr,← integral_add (hi _) (hi _)]
    apply integral_congr_ae
    filter_upwards with g
    simp only [H,evenP,leg,dir,inner_add_left,real_inner_smul_left,neg_mul,
      ← sub_eq_add_neg,mul_add,height,coord,north,z]
  rw [hb,he,conv]
  ring

end Track175.Rotation
