module

public import Track175.RotationMean
public import Track175.CutTransfer

@[expose] public section

/-! Spatial probabilities averaged over the orthogonal group. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Set Filter
set_option maxHeartbeats 1500000
open scoped Classical

abbrev Sample := Group3 × Torus
def μ : Measure Sample := law.prod haar
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def X (A : Set Torus) (p : ℝ) (u : Space) (s : Sample) : ℝ :=
  if s.2 + wrap p (action s.1 u) ∈ A then 1 else 0

def E (A : Set Torus) (f : Sample → ℝ) : ℝ := (∫ s, f s ∂μ) / density A

def joint (p : ℝ) (A : Set Torus) (u v w : Space) : ℝ :=
  E A (X A p u * (X A p v * X A p w))

def triple (p : ℝ) (A : Set Torus) (u v : Space) := joint p A 0 u v

variable {A : Set Torus} {p : ℝ}

theorem measurable_X (hA : MeasurableSet A) (p : ℝ) (u : Space) : Measurable (X A p u) := by
  have he : Continuous (fun s : Sample => s.2 + wrap p (action s.1 u)) :=
    continuous_snd.add ((continuous_wrap p).comp ((orbit u).comp continuous_fst))
  exact Measurable.ite (he.measurable hA) measurable_const measurable_const

theorem bounds (A : Set Torus) (p : ℝ) (u : Space) (s : Sample) :
    0 ≤ X A p u s ∧ X A p u s ≤ 1 := by
  unfold X; split <;> norm_num

def Good (f : Sample → ℝ) := Measurable f ∧ ∀ s, 0 ≤ f s ∧ f s ≤ 1

theorem good (hA : MeasurableSet A) (p : ℝ) (u : Space) : Good (X A p u) :=
  ⟨measurable_X hA p u, bounds A p u⟩

theorem Good.mul {f g : Sample → ℝ} (hf : Good f) (hg : Good g) : Good (f*g) :=
  ⟨hf.1.mul hg.1, fun s => ⟨mul_nonneg (hf.2 s).1 (hg.2 s).1,
    (mul_le_of_le_one_left (hg.2 s).1 (hf.2 s).2).trans (hg.2 s).2⟩⟩

theorem Good.integrable {f : Sample → ℝ} (hf : Good f) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.1.aestronglyMeasurable
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.2 s).1]; exact (hf.2 s).2)

theorem E_reduce {f : Sample → ℝ} (hf : Good f) :
    E A f = ∫ g, (∫ x, f (g,x) ∂haar) / density A ∂law := by
  rw [E,μ,integral_prod f hf.integrable,integral_div]

theorem E_mono {f g : Sample → ℝ} (hf : Good f) (hg : Good g) (h : ∀ s, f s ≤ g s) :
    E A f ≤ E A g :=
  div_le_div_of_nonneg_right (integral_mono hf.integrable hg.integrable h) ENNReal.toReal_nonneg

theorem E_nonneg {f : Sample → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ E A f :=
  div_nonneg (integral_nonneg h) ENNReal.toReal_nonneg

theorem wrap_sub (p : ℝ) (u v : Space) : wrap p (u-v) = wrap p u - wrap p v := by
  rw [eq_sub_iff_add_eq, ← wrap_add, sub_add_cancel]

theorem wrap_zero (p : ℝ) : wrap p 0 = 0 := by
  simpa only [zero_add,add_eq_left] using (wrap_add p 0 0).symm

theorem single (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    E A (X A p u) = 1 := by
  rw [E_reduce (good hA _ _)]
  have he (g : Group3) : (∫ x, X A p u (g,x) ∂haar) = density A := by
    let f := A.indicator (fun _ : Torus => (1:ℝ))
    have hx : (fun x => X A p u (g,x)) = fun x => f (x + wrap p (action g u)) := by
      funext x; simp [X,f,indicator]
    rw [hx,integral_add_right_eq_self]
    simp [f, integral_indicator hA, density,measureReal_def]
  simp_rw [he]
  simp [hd.ne']

theorem pair (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u v : Space) :
    E A (X A p u * X A p v) = radial p A ‖v-u‖ := by
  rw [E_reduce ((good hA _ _).mul (good hA _ _)), ← pair_mean hA hd]
  apply integral_congr_ae
  filter_upwards with g
  let d := wrap p (action g (v-u))
  let C := A ∩ shifted A d
  let f := C.indicator (fun _ : Torus => (1:ℝ))
  have he : (fun x => (X A p u * X A p v) (g,x)) =
      fun x => f (x + wrap p (action g u)) := by
    funext x
    have hh : x + wrap p (action g u) + d = x + wrap p (action g v) := by
      unfold d
      rw [add_assoc, ← wrap_add, ← map_add, add_sub_cancel]
    simp only [Pi.mul_apply,X,f,C,indicator,mem_inter_iff,shifted,mem_preimage,hh]
    split_ifs <;> norm_num <;> tauto
  rw [he, integral_add_right_eq_self, correlation_eq hA]
  have hc : MeasurableSet C := hA.inter (measurable_shifted hA d)
  rw [show f = C.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator hc,setIntegral_const]
  simp [C,d]

theorem move_joint (hA : MeasurableSet A) (p : ℝ) (u v w : Space) :
    joint p A u v w = triple p A (v-u) (w-u) := by
  unfold triple joint
  rw [E_reduce ((good hA _ _).mul ((good hA _ _).mul (good hA _ _))),
      E_reduce ((good hA _ _).mul ((good hA _ _).mul (good hA _ _)))]
  apply integral_congr_ae
  filter_upwards with g
  let f := fun x => (X A p 0 * (X A p (v-u) * X A p (w-u))) (g,x)
  have he : (fun x => (X A p u * (X A p v * X A p w)) (g,x)) =
      fun x => f (x + wrap p (action g u)) := by
    funext x
    have hh (y : Space) : x + wrap p (action g u) + wrap p (action g (y-u)) =
        x + wrap p (action g y) := by
      rw [add_assoc, ← wrap_add, ← map_add, add_sub_cancel]
    simp only [f,Pi.mul_apply,X,hh,map_zero,wrap_zero,add_zero]
  rw [he, integral_add_right_eq_self]

theorem triple_congr (hA : MeasurableSet A) (p : ℝ) {u v u' v' : Space}
    (hu : ‖u‖ = ‖u'‖) (hv : ‖v‖ = ‖v'‖) (hw : ‖u-v‖ = ‖u'-v'‖) :
    triple p A u v = triple p A u' v' := by
  unfold triple joint
  rw [E_reduce ((good hA _ _).mul ((good hA _ _).mul (good hA _ _))),
      E_reduce ((good hA _ _).mul ((good hA _ _).mul (good hA _ _)))]
  let b := fun (y : Space) (x : Torus) => if x + wrap p y ∈ A then (1:ℝ) else 0
  let f := fun (y z : Space) => (∫ x, b 0 x * (b y x * b z x) ∂haar) / density A
  simpa only [f,b,X,Pi.mul_apply,map_zero] using triangle_mean f hu hv hw

end Track175.Occupation
