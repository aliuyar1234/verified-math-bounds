import AmbidextrousSofa.OrderedIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace AmbidextrousSofa.Ordered
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def switchScore (f g : ℝ → ℝ) (l r x : ℝ) : ℝ :=
  (∫ y in l..x, f y) + ∫ y in x..r, g y

private theorem score_difference {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (l r x y : ℝ) :
    switchScore f g l r y-switchScore f g l r x =
      (∫ w in x..y, f w)-(∫ w in x..y, g w) := by
  have hp := integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable l x) (hf.intervalIntegrable x y)
  have hq := integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable x y) (hg.intervalIntegrable y r)
  unfold switchScore
  linarith only [hp,hq]

theorem switch_equality {f g : ℝ → ℝ} {l r x : ℝ} (hf : Continuous f) (hg : Continuous g)
    (opt : IsLocalMax (switchScore f g l r) x) : f x = g x := by
  have dh := (integral_hasDerivAt_right (hf.intervalIntegrable l x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).add
    (integral_hasDerivAt_left (hg.intervalIntegrable x r)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
  have he := opt.hasDerivAt_eq_zero dh
  linarith

private theorem switch_sides {f g : ℝ → ℝ} {l r x : ℝ} (hf : Continuous f) (hg : Continuous g)
    (opt : IsLocalMax (switchScore f g l r) x) :
    (¬ ∀ y < x, f y < g y) ∧ (¬ ∀ y > x, g y < f y) := by
  have hval := switch_equality hf hg opt
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp opt
  constructor
  · intro h
    let y := x-d/2
    have hy : y < x := by dsimp [y]; linarith
    have hdist : dist y x < d := by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hy)]; dsimp [y]; linarith
    have hi := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hy hf.continuousOn hg.continuousOn
      (fun z hz => by rcases hz.2.lt_or_eq with k | rfl; exact (h z k).le; exact hval.le)
      ⟨y,⟨le_rfl,hy.le⟩,h y hy⟩
    have hs := score_difference hf hg l r y x
    linarith only [hs,hi,hd' hdist]
  · intro h
    let y := x+d/2
    have hy : x < y := by dsimp [y]; linarith
    have hdist : dist y x < d := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy)]; dsimp [y]; linarith
    have hi := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hy hg.continuousOn hf.continuousOn
      (fun z hz => (h z hz.1).le) ⟨y,⟨hy.le,le_rfl⟩,h y hy⟩
    have hs := score_difference hf hg l r x y
    linarith only [hs,hi,hd' hdist]

private theorem left_arm {t n b c x : ℝ} (hk : 0 < t+n) (hx : x ≤ (n-c+b)/(t+n)) :
    tent t n b c x = t*x-b := by
  unfold tent
  exact min_eq_left (by linarith [(le_div_iff₀ hk).mp hx])

private theorem right_arm {t n b c x : ℝ} (hk : 0 < t+n) (hx : (n-c+b)/(t+n) ≤ x) :
    tent t n b c x = n*(1-x)-c := by
  unfold tent
  exact min_eq_right (by linarith [(div_le_iff₀ hk).mp hx])

private theorem tent_left_lipschitz {t n x y : ℝ} (hk : 0 ≤ t+n) (hy : y ≤ x) (b c : ℝ) :
    tent t n b c x+t*(y-x) ≤ tent t n b c y := by
  have h₁ := min_le_left (t*x-b) (n*(1-x)-c)
  have h₂ := min_le_right (t*x-b) (n*(1-x)-c)
  unfold tent
  exact le_min (by linarith) (by nlinarith only [h₂,mul_nonneg hk (sub_nonneg.mpr hy)])

private theorem tent_right_lipschitz {t n x y : ℝ} (hk : 0 ≤ t+n) (hy : x ≤ y) (b c : ℝ) :
    tent t n b c x-n*(y-x) ≤ tent t n b c y := by
  have h₁ := min_le_left (t*x-b) (n*(1-x)-c)
  have h₂ := min_le_right (t*x-b) (n*(1-x)-c)
  unfold tent
  exact le_min (by nlinarith only [h₁,mul_nonneg hk (sub_nonneg.mpr hy)]) (by linarith)

/-- A genuine internal switch lies strictly between the two peaks, even when
other labels have zero duration or several choices of maximiser exist. -/
theorem optimal_switch {t₁ n₁ b₁ c₁ t₂ n₂ b₂ c₂ l r x : ℝ}
    (hk₁ : 0 < t₁+n₁) (hk₂ : 0 < t₂+n₂) (ht : t₂ < t₁) (hn : n₁ < n₂)
    (opt : IsLocalMax (switchScore (tent t₁ n₁ b₁ c₁) (tent t₂ n₂ b₂ c₂) l r) x) :
    (n₁-c₁+b₁)/(t₁+n₁) < x ∧ x < (n₂-c₂+b₂)/(t₂+n₂) ∧
      (n₁+t₂)*x = n₁-c₁+b₂ := by
  have hf : Continuous (tent t₁ n₁ b₁ c₁) := by unfold tent; fun_prop
  have hg : Continuous (tent t₂ n₂ b₂ c₂) := by unfold tent; fun_prop
  have he := switch_equality hf hg opt
  obtain ⟨hl,hr⟩ := switch_sides hf hg opt
  have h₁ : (n₁-c₁+b₁)/(t₁+n₁) < x := by
    by_contra! h
    apply hl
    intro y hy
    have hh := tent_left_lipschitz hk₂.le hy.le b₂ c₂
    rw [← he,left_arm hk₁ h] at hh
    rw [left_arm hk₁ (hy.le.trans h)]
    nlinarith only [hh,mul_pos (sub_pos.mpr ht) (sub_pos.mpr hy)]
  have h₂ : x < (n₂-c₂+b₂)/(t₂+n₂) := by
    by_contra! h
    apply hr
    intro y hy
    have hh := tent_right_lipschitz hk₁.le hy.le b₁ c₁
    rw [he,right_arm hk₂ h] at hh
    rw [right_arm hk₂ (h.trans hy.le)]
    nlinarith only [hh,mul_pos (sub_pos.mpr hn) (sub_pos.mpr hy)]
  rw [right_arm hk₁ h₁.le,left_arm hk₂ h₂.le] at he
  exact ⟨h₁,h₂,by linarith only [he]⟩

end AmbidextrousSofa.Ordered
