import AmbidextrousSofa.OrderedIntegral
import AmbidextrousSofa.LossBounds

namespace AmbidextrousSofa.Outer
open Set MeasureTheory intervalIntegral

structure Edge where
  slopeStep : ℝ
  switchAt : ℝ

/-- Each prefix represents one wall, after subtracting the constant wall. -/
noncomputable def prefixMax (x : ℝ) : List Edge → ℝ
  | [] => 0
  | e::es => max 0 (e.slopeStep*(e.switchAt-x)+prefixMax x es)

noncomputable def hingeSum (x : ℝ) : List Edge → ℝ
  | [] => 0
  | e::es => e.slopeStep * max 0 (e.switchAt-x) + hingeSum x es

theorem hingeSum_nonneg {es : List Edge} (hs : ∀ e ∈ es, 0 ≤ e.slopeStep) (x : ℝ) :
    0 ≤ hingeSum x es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact add_nonneg (mul_nonneg (hs e (by simp)) (le_max_left ..))
      (ih (fun f hf => hs f (List.mem_cons_of_mem _ hf)))

theorem hingeSum_zero {es : List Edge} {x : ℝ} (h : ∀ e ∈ es, e.switchAt ≤ x) :
    hingeSum x es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [hingeSum,max_eq_left (sub_nonpos.mpr (h e (by simp))),
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    simp

theorem ordered_prefix {es : List Edge} (hs : ∀ e ∈ es, 0 ≤ e.slopeStep)
    (ord : es.Pairwise (fun i j => j.switchAt ≤ i.switchAt)) (x : ℝ) :
    prefixMax x es = hingeSum x es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hs e (by simp)
    have htail (f) (hf : f ∈ es) := hs f (List.mem_cons_of_mem _ hf)
    have hh := List.pairwise_cons.mp ord
    rw [prefixMax,hingeSum,ih htail hh.2]
    by_cases h : x ≤ e.switchAt
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (add_nonneg
        (mul_nonneg he (sub_nonneg.mpr h)) (hingeSum_nonneg htail x))]
    · have h' := (le_of_not_ge h)
      rw [hingeSum_zero (fun f hf => (hh.1 f hf).trans h'),max_eq_left (sub_nonpos.mpr h')]
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr h'))]

theorem quarter_hinge_integral {p q : ℝ} (h : p ∈ Icc 0 q) :
    (∫ x in (0:ℝ)..q, max 0 (p-x)) = p^2/2 := by
  have hc : Continuous (fun x : ℝ => max 0 (p-x)) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p q)]
  have he : (∫ x in (0:ℝ)..p, max 0 (p-x)) = ∫ x in (0:ℝ)..p, p-x := by
    apply integral_congr_Ioo_of_le h.1
    intro x hx
    exact max_eq_right (sub_nonneg.mpr hx.2.le)
  have he' : (∫ x in p..q, max 0 (p-x)) = ∫ _ in p..q, (0:ℝ) := by
    apply integral_congr_Ioo_of_le h.2
    intro x hx
    exact max_eq_left (sub_nonpos.mpr hx.1.le)
  have hlin : (∫ x in (0:ℝ)..p, p-x) = (∫ _ in (0:ℝ)..p, p) - ∫ x in (0:ℝ)..p, x :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 p)
      ((by fun_prop : Continuous (fun x : ℝ => x)).intervalIntegrable 0 p)
  rw [he,he', hlin, intervalIntegral.integral_const,integral_id]
  simp
  ring

noncomputable def energy : List Edge → ℝ
  | [] => 0
  | e::es => e.slopeStep*e.switchAt^2/2 + energy es

private theorem hingeSum_continuous (es : List Edge) : Continuous (fun x => hingeSum x es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih => unfold hingeSum; fun_prop

theorem exact_quarter_integral {q u : ℝ} {es : List Edge}
    (hs : ∀ e ∈ es, 0 ≤ e.slopeStep) (hc : ∀ e ∈ es, e.switchAt ∈ Icc 0 q)
    (ord : es.Pairwise (fun i j => j.switchAt ≤ i.switchAt)) :
    (∫ x in (0:ℝ)..q, u+prefixMax x es) = q*u+energy es := by
  simp_rw [ordered_prefix hs ord]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((hingeSum_continuous es).intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,add_right_inj]
  clear hs ord u
  induction es with
  | nil => simp [hingeSum,energy]
  | cons e es ih =>
    simp only [hingeSum,energy]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x : ℝ => e.slopeStep*max 0 (e.switchAt-x))).intervalIntegrable _ _)
      ((hingeSum_continuous es).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      quarter_hinge_integral (hc e (by simp)), ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))]
    ring

end AmbidextrousSofa.Outer
