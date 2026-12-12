module

public import Track175.FullEnergy

@[expose] public section

/-! Bounded measurable real fields and averaging against a Legendre
function of one direction. The scale is the dimension 2l+1. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real Filter Legendre
open scoped RealInnerProductSpace
set_option maxHeartbeats 550000

def Field {α : Type} [MeasurableSpace α] (f : α → ℝ) :=
  Measurable f ∧ ∃ c : ℝ, ∀ u, |f u| ≤ c

namespace Field
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {f g : α → ℝ}

theorem const (a : ℝ) : Field (fun _ : α => a) :=
  ⟨measurable_const, |a|, fun _ => le_rfl⟩

theorem comp (hf : Field f) {u : β → α} (hu : Measurable u) : Field (fun b => f (u b)) := by
  obtain ⟨h,c,hc⟩ := hf
  exact ⟨h.comp hu,c,fun _ => hc _⟩

theorem mul (hf : Field f) (hg : Field g) : Field (fun u => f u * g u) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨h',d,hd⟩ := hg
  refine ⟨h.mul h',c*d,fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc _) (hd _) (abs_nonneg _) ((abs_nonneg _).trans (hc u))

theorem add (hf : Field f) (hg : Field g) : Field (fun u => f u + g u) := by
  obtain ⟨h,c,hc⟩ := hf
  obtain ⟨h',d,hd⟩ := hg
  exact ⟨h.add h',c+d,fun u => (abs_add_le _ _).trans (add_le_add (hc _) (hd _))⟩

theorem sub (hf : Field f) (hg : Field g) : Field (fun u => f u - g u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem integrable (hf : Field f) (ν : Measure α) [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨h,c,hc⟩ := hf
  exact (integrable_const c).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hc _)

theorem average (ν : Measure β) [IsProbabilityMeasure ν] {H : α → β → ℝ}
    (h : Field (Function.uncurry H)) : Field (fun u => ∫ g, H u g ∂ν) := by
  obtain ⟨hm,c,hc⟩ := h
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable,c,fun u => ?_⟩
  have he : ∀ᵐ g ∂ν, ‖H u g‖ ≤ c := Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs]; exact hc (u,g)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const he

end Field

theorem Good.field {f : Sample → ℝ} (hf : Good f) : Field f :=
  ⟨hf.1,1,fun u => by rw [abs_of_nonneg (hf.2 _).1]; exact (hf.2 _).2⟩

def Y (A : Set Torus) (p r : ℝ) (s : Sample) (g : Group3) := X A p (r • north g) s

def zonal (l : ℕ) (g : Group3) := (2*l+1:ℝ) * P (height g) l

def proj (A : Set Torus) (p r : ℝ) (l : ℕ) (s : Sample) :=
  ∫ g, zonal l g * Y A p r s g ∂law

theorem zonal_field (l : ℕ) : Field (zonal l) := by
  refine ⟨(continuous_const.mul ((continuous_P l).comp height_cont)).measurable,
    2*l+1,fun g => ?_⟩
  rw [zonal,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*l+1:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (bounded (height_bound g) _)

variable {A : Set Torus} {p : ℝ}

theorem y_field (hA : MeasurableSet A) (p r : ℝ) : Field (Function.uncurry (Y A p r)) := by
  have hn : Continuous (fun z : Sample × Group3 => r • north z.2) := by
    have he := north_cont
    fun_prop
  have hh : Continuous (fun z : Sample × Group3 =>
      z.1.2 + wrap p (action z.1.1 (r • north z.2))) :=
    (continuous_snd.comp continuous_fst).add ((continuous_wrap p).comp
      (action_continuous.comp ((continuous_fst.comp continuous_fst).prodMk hn)))
  refine ⟨Measurable.ite (hh.measurable hA) measurable_const measurable_const,1,fun z => ?_⟩
  obtain ⟨hu,hv⟩ := bounds A p (r • north z.2) z.1
  exact (abs_of_nonneg hu).le.trans hv

theorem proj_field (hA : MeasurableSet A) (p r : ℝ) (l : ℕ) : Field (proj A p r l) :=
  Field.average law (H := fun s g => zonal l g * Y A p r s g)
    (((zonal_field l).comp measurable_snd).mul (y_field hA p r))

theorem proj_avg (hA : MeasurableSet A) (p r : ℝ) (l : ℕ)
    {f : Sample → ℝ} (hf : Field f) :
    E A (f * proj A p r l) = ∫ g, zonal l g * E A (f * X A p (r • north g)) ∂law := by
  let H (s : Sample) (g : Group3) := zonal l g * (f s * Y A p r s g)
  have hh : Field (Function.uncurry H) :=
    ((zonal_field l).comp measurable_snd).mul
      ((hf.comp measurable_fst).mul (y_field hA p r))
  have he (s : Sample) : (f * proj A p r l) s = ∫ g, H s g ∂law := by
    simp only [H,Pi.mul_apply,proj,mul_left_comm (zonal _ _) (f s),integral_const_mul]
  rw [E]
  simp_rw [he]
  rw [integral_integral_swap (hh.integrable _),← integral_div]
  apply integral_congr_ae
  filter_upwards with g
  simp only [H,integral_const_mul,E,Pi.mul_apply,Y,mul_div_assoc]

end Track175.Occupation
