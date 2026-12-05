import Polya.UniversalImprovement

noncomputable section
namespace Polya
open Set

def leastNovemberMomentum (r f : ℝ) :=
  max 0 (r*f-Real.sqrt ((1-f)*(1-r^2*f)))

private theorem momentum_ball {r f p : ℝ} :
    f*(1+r^2-2*r*p) ≤ 1-p^2 ↔ (p-r*f)^2 ≤ (1-f)*(1-r^2*f) := by
  constructor <;> intro h <;> nlinarith only [h]

private theorem least_momentum {r f : ℝ} (hr : 0<r) (hf : 0≤f) (hf1 : f≤1)
    (fr : r^2*f≤1) :
    let p := leastNovemberMomentum r f
    p∈Icc (-1:ℝ) 1 ∧ f*(1+r^2-2*r*p)≤1-p^2 ∧
      ∀ q, f*(1+r^2-2*r*q)≤1-q^2 → p ≤ |q| := by
  let D := (1-f)*(1-r^2*f)
  let p := leastNovemberMomentum r f
  have hd : 0≤D := mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr fr)
  have ss := Real.sq_sqrt hd
  have sn := Real.sqrt_nonneg D
  have rp := mul_nonneg hr.le hf
  have rf1 : r*f≤1 := by
    rcases le_total r 1 with h|h
    · exact (mul_le_mul_of_nonneg_right h hf).trans (by simpa using hf1)
    · have h' := mul_le_mul_of_nonneg_right (show r≤r^2 by nlinarith [mul_nonneg (sub_nonneg.mpr h) hr.le]) hf
      exact h'.trans fr
  have lo : r*f-Real.sqrt D ≤ p := le_max_right ..
  have p0 : 0≤p := le_max_left ..
  have hi : p≤r*f := max_le rp (sub_le_self _ sn)
  refine ⟨⟨by linarith,hi.trans rf1⟩,momentum_ball.mpr ?_,?_⟩
  · have u : 0≤r*f-p := sub_nonneg.mpr hi
    have le : r*f-p≤Real.sqrt D := by linarith
    have hh := pow_le_pow_left₀ u le 2
    nlinarith only [hh,ss]
  · intro q hq
    have hh := momentum_ball.mp hq
    have gt : r*f-Real.sqrt D ≤ q := by
      by_contra! h
      have above : Real.sqrt D < r*f-q := by linarith
      nlinarith only [hh,ss,pow_lt_pow_left₀ above sn (by decide : (2:ℕ)≠0)]
    exact max_le (abs_nonneg _) (gt.trans (le_abs_self _))

/-- The h=0 radial maximum equals the November functional written in
occupation variables, including its nonnegative least-momentum choice. -/
theorem november_occupation_formula {a b r : ℝ} (hr : 0<r) (hr1 : r≠1) (hb : 0≤b) :
    IsGreatest ((fun f : ℝ=>f*(a-r^2-b*(leastNovemberMomentum r f)^2)) ''
      {f : ℝ | 0≤f ∧ f≤1 ∧ r^2*f≤1}) (radialValue a b r 0) := by
  obtain ⟨p,hp,atp,all⟩ := envelope_attains a b r 0 hr hr1
  simp only [zero_mul,add_zero] at atp all
  have zero : 0≤radialValue a b r 0 := by
    simpa [oldScore,occupationOne] using all 1 (by constructor <;> norm_num)
  have den (q : ℝ) (hq : q∈Icc (-1:ℝ) 1) : 0<1+r^2-2*r*q := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr1),mul_nonneg hr.le (sub_nonneg.mpr hq.2)]
  have upper (f : ℝ) (hf : 0≤f ∧ f≤1 ∧ r^2*f≤1) :
      f*(a-r^2-b*(leastNovemberMomentum r f)^2)≤radialValue a b r 0 := by
    obtain ⟨hq,he,_⟩ := least_momentum hr hf.1 hf.2.1 hf.2.2
    let q := leastNovemberMomentum r f
    have hc : f≤occupationOne r q := (le_div_iff₀ (den _ hq)).mpr he
    by_cases h : 0≤a-r^2-b*q^2
    · exact (mul_le_mul_of_nonneg_right hc h).trans (all q hq)
    · exact (mul_nonpos_of_nonneg_of_nonpos hf.1 (le_of_not_ge h)).trans zero
  refine ⟨?_,fun _ ⟨f,hf,he⟩=>he ▸ upper f hf⟩
  let f := occupationOne r p
  have p2 : p^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [hp.1] : 0≤p+1)]
  have hf : 0≤f := div_nonneg (sub_nonneg.mpr p2) (den _ hp).le
  have h1 : f≤1 := (div_le_one (den _ hp)).mpr (by nlinarith [sq_nonneg (r-p)])
  have h2 : r^2*f≤1 := by
    change r^2*((1-p^2)/_)≤1
    rw [mul_div_assoc',div_le_one (den _ hp)]
    nlinarith [sq_nonneg (1-r*p)]
  have feasible := And.intro hf (And.intro h1 h2)
  have e := (least_momentum hr hf h1 h2).2.2 p (by dsimp [f,occupationOne]; rw [div_mul_cancel₀ _ (den p hp).ne'])
  have hq0 : 0≤leastNovemberMomentum r f := le_max_left ..
  have hq := pow_le_pow_left₀ hq0 e 2
  rw [sq_abs] at hq
  refine ⟨f,feasible,le_antisymm (upper f feasible) ?_⟩
  rw [atp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hq hb) _) hf

open MeasureTheory
open scoped ENNReal

/-- November objective with the pointwise supremum taken over occupation. -/
def wangXieNovemberJ (n : ℕ) (a b : ℝ) :=
  ∫ r in Ioi (0:ℝ), (n:ℝ)*r^(n-1)*sSup
    ((fun f : ℝ=>f*(a-r^2-b*(leastNovemberMomentum r f)^2)) ''
      {f : ℝ | 0≤f ∧ f≤1 ∧ r^2*f≤1})

theorem november_integral_equivalence (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0≤b) :
    wangXieNovemberJ n a b = novemberJ n a b 0 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with r hr h1
  have H := november_occupation_formula (a:=a) hr h1 hb
  rw [H.isLUB.csSup_eq ⟨_,H.1⟩]

def optimizedWangXie (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : {x : ℝ // 1<x}, ENNReal.ofReal (((a.val-1)/wangXieNovemberJ n a (2/n))^((2:ℝ)/n))

theorem signed_beats_wang_xie {n : ℕ} (hn : 2≤n) : optimizedWangXie n < bestSigned n := by
  have H : optimizedWangXie n=bestNovember n := by
    unfold optimizedWangXie bestNovember trialCoefficient
    simp_rw [november_integral_equivalence n _ (by positivity : 0≤2/(n:ℝ))]
  rw [H]
  exact universal_strict_improvement hn

end Polya

