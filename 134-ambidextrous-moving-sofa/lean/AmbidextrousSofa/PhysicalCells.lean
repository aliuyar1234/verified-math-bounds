import AmbidextrousSofa.FinitePoses
import AmbidextrousSofa.DeficitIntegral
import AmbidextrousSofa.Hinge

namespace AmbidextrousSofa.Slices
open Set MeasureTheory intervalIntegral

noncomputable def mean (l r : ℝ) (f : ℝ → ℝ) := (∫ x in l..r, f x)/(r-l)

theorem mean_mono {l r : ℝ} (h : l<r) {f g : ℝ → ℝ}
    (hi : IntervalIntegrable f volume l r) (hj : IntervalIntegrable g volume l r)
    (bound : ∀ x ∈ Icc l r, f x ≤ g x) : mean l r f ≤ mean l r g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on h.le hi hj bound) (sub_nonneg.mpr h.le)

theorem mean_linear {l r : ℝ} (h : l<r) (A B : ℝ) :
    mean l r (fun x => A*x+B)= A*((l+r)/2)+B := by
  unfold mean
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => A*x)).intervalIntegrable l r)
    (continuous_const.intervalIntegrable l r),intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

theorem mean_const {l r : ℝ} (h : l<r) (k : ℝ) : mean l r (fun _ => k)=k := by
  simpa only [zero_mul,zero_add] using mean_linear h 0 k

theorem mean_add {l r : ℝ} {f g : ℝ → ℝ} (hi : IntervalIntegrable f volume l r)
    (hj : IntervalIntegrable g volume l r) :
    mean l r (fun x => f x+g x)=mean l r f+mean l r g := by
  unfold mean
  rw [intervalIntegral.integral_add hi hj,add_div]

theorem mean_scale (l r k : ℝ) (f : ℝ → ℝ) :
    mean l r (fun x => k*f x)=k*mean l r f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

structure SliceBody (s : Set Plane) (z : ℝ) : Prop where
  compact : IsCompact s
  proj : Prod.fst '' s = Icc 0 1
  box : ∀ p ∈ s, p.2 ∈ Icc 0 z

theorem SliceBody.nonempty {s z} (b : SliceBody s z) : s.Nonempty := by
  obtain ⟨p,hp,_⟩ := b.proj.symm ▸ (show (0:ℝ) ∈ Icc 0 1 by simp)
  exact ⟨p,hp⟩

theorem SliceBody.extrema {s z} (b : SliceBody s z) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ lower s x ∧ lower s x ≤ upper s x ∧ upper s x ≤ z := by
  obtain ⟨hl,hu⟩ := extrema_mem b.compact (b.proj.symm ▸ hx)
  exact ⟨(b.box _ hl).1,((fiber_interval b.compact x) hu).1,(b.box _ hu).2⟩

noncomputable def bottom (s : Set Plane) := lower s
noncomputable def top (s : Set Plane) (z x : ℝ) := z-upper s x

theorem SliceBody.integrable_extrema {s z} (b : SliceBody s z) :
    IntegrableOn (bottom s) (Icc 0 1) ∧ IntegrableOn (top s z) (Icc 0 1) := by
  have hb (x) (hx : x ∈ Icc 0 1) := b.extrema hx
  constructor
  · apply (integrable_const z (μ:=volume.restrict (Icc (0:ℝ) 1))).mono'
      (lower_measurable b.compact).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with x hx
    dsimp [bottom]
    rw [abs_of_nonneg (hb x hx).1]
    exact (hb x hx).2.1.trans (hb x hx).2.2
  · apply (integrable_const z (μ:=volume.restrict (Icc (0:ℝ) 1))).mono'
      (measurable_const.sub (upper_measurable b.compact)).aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with x hx
    dsimp [top]
    rw [abs_of_nonneg (sub_nonneg.mpr (hb x hx).2.2)]
    linarith [(hb x hx).1,(hb x hx).2.1]

theorem inside_integrable {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) {l r : ℝ} (h : l≤r)
    (hl : 0≤l) (hr : r≤1) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  exact hf.mono_set (fun _ hx => ⟨hl.trans hx.1.le,hx.2.trans hr⟩)

theorem SliceBody.mean_bounds {s z} (b : SliceBody s z) {l r : ℝ} (h : l<r)
    (hl : 0≤l) (hr : r≤1) :
    0 ≤ mean l r (bottom s) ∧ 0 ≤ mean l r (top s z) ∧
      mean l r (bottom s)+mean l r (top s z) ≤ z := by
  obtain ⟨h₁,h₂⟩ := b.integrable_extrema
  have hi := inside_integrable h₁ h.le hl hr
  have hj := inside_integrable h₂ h.le hl hr
  have hb (x) (hx : x ∈ Icc l r) := b.extrema (x:=x) ⟨hl.trans hx.1,hx.2.trans hr⟩
  have z0 : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume l r := intervalIntegrable_const
  have z1 : IntervalIntegrable (fun _ : ℝ => z) volume l r := intervalIntegrable_const
  refine ⟨(mean_const h 0).symm.le.trans (mean_mono h z0 hi (fun x hx => (hb x hx).1)),
    (mean_const h 0).symm.le.trans (mean_mono h z0 hj (fun x hx => sub_nonneg.mpr (hb x hx).2.2)),?_⟩
  rw [← mean_add hi hj]
  apply le_trans _ (mean_const h z).le
  apply mean_mono h (hi.add hj) z1
  intro x hx
  dsimp only [bottom,top]
  linarith [(hb x hx).2.1]

theorem SliceBody.outer_rows {s z} (b : SliceBody s z) {c sn l r : ℝ}
    (hc : 0<c) (hs : 0<sn) (pose : UpwardPose s c sn z) (h : l<r)
    (hl : 0≤l) (hr : r≤1) :
    leftWall s c sn/c-mean l r (bottom s) ≤ sn/c*((l+r)/2) ∧
    rightWall s c sn/sn-mean l r (bottom s) ≤ c/sn*(1-(l+r)/2) := by
  let P := leftWall s c sn
  let Q := rightWall s c sn
  have hi := inside_integrable b.integrable_extrema.1 h.le hl hr
  have hw (x) (hx : x ∈ Icc l r) :=
    (normalized_walls b.compact b.nonempty hc hs pose (extrema_mem b.compact
      (b.proj.symm ▸ (show x ∈ Icc 0 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩))).1).1
  have a : mean l r (fun x => (-sn/c)*x+P/c) ≤ mean l r (bottom s) := by
    apply mean_mono h ((by fun_prop : Continuous (fun x : ℝ => (-sn/c)*x+P/c)).intervalIntegrable l r) hi
    intro x hx
    have hh := (max_le_iff.mp (hw x hx)).1
    change (P-sn*x)/c ≤ bottom s x at hh
    exact (by ring : _ = _).le.trans hh
  have d : mean l r (fun x => (c/sn)*x+(Q/sn-c/sn)) ≤ mean l r (bottom s) := by
    apply mean_mono h ((by fun_prop : Continuous (fun x : ℝ => (c/sn)*x+(Q/sn-c/sn))).intervalIntegrable l r) hi
    intro x hx
    have hh := (max_le_iff.mp (hw x hx)).2
    change (Q-c*(1-x))/sn ≤ bottom s x at hh
    exact (by ring : _ = _).le.trans hh
  rw [mean_linear h] at a d
  change P/c-_ ≤ _ ∧ Q/sn-_ ≤ _
  constructor
  · rw [neg_div] at a
    linarith only [a]
  · rw [mul_sub,mul_one]
    linarith only [d]

end AmbidextrousSofa.Slices
