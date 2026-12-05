import Dobrowolski.Auxiliary.Cells

namespace Dobrowolski.Auxiliary

open Real

set_option exponentiation.threshold 16384

theorem real_aux_bound {x : ℝ} (hx : 0 ≤ x) :
    product terms x ≤ exp (1000*(x-1725/1000)) := by
  have hs : ((17817/100000 : ℚ) : ℝ) ≤ exp (-((1725/1000 : ℚ) : ℝ)) := by
    simpa using real_scale
  by_cases hu : x ≤ 32
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      covers_sound (by norm_num) hs 14 (by norm_num) real_cover (x := x) (by simpa using hx) (by simpa using hu)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      large (t := terms) (by norm_num) hs (by decide +kernel) (by decide +kernel) (le_of_not_ge hu)

theorem complex_aux_bound {x : ℝ} (hx : 0 ≤ x) :
    product absoluteTerms x ≤ exp (1000*(x-(-340/1000))) := by
  have hs : ((140494/100000 : ℚ) : ℝ) ≤ exp (-((-340/1000 : ℚ) : ℝ)) := by
    have h := complex_scale
    norm_num at h ⊢
    exact h
  by_cases hu : x ≤ 32
  · simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      covers_sound (by norm_num) hs 14 (by norm_num) complex_cover (x := x) (by simpa using hx) (by simpa using hu)
  · simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      large (t := absoluteTerms) (by norm_num) hs (by decide +kernel) (by decide +kernel) (le_of_not_ge hu)

noncomputable def logLoss (t : Terms) (x : ℝ) : ℝ :=
  (t.map fun (w,p) => (w:ℝ) * log |poly p x|).sum / 1000

private theorem product_logs (t : Terms) (x : ℝ) (h : ∀ a ∈ t, poly a.2 x ≠ 0) :
    0 < product t x ∧ log (product t x) = (t.map fun (w,p) => (w:ℝ)*log |poly p x|).sum := by
  induction t with
  | nil => simp [product]
  | cons a t ih =>
    obtain ⟨w,p⟩ := a
    have hh := h (w,p) (by simp)
    obtain ⟨hpos,hlog⟩ := ih (fun a ha => h a (by simp [ha]))
    have hpow : 0 < |poly p x|^w := pow_pos (abs_pos.mpr hh) _
    change 0 < |poly p x|^w * product t x ∧
      log (|poly p x|^w * product t x) = (w:ℝ) * log |poly p x| + _
    exact ⟨mul_pos hpow hpos, by rw [Real.log_mul hpow.ne' hpos.ne', log_pow, hlog, List.sum_eq_foldr]⟩

private theorem logarithmic_bound {t : Terms} {x c : ℝ} (h : ∀ a ∈ t, poly a.2 x ≠ 0)
    (hb : product t x ≤ exp (1000*(x-c))) : c ≤ x-logLoss t x := by
  obtain ⟨hp,hl⟩ := product_logs t x h
  have hh := Real.log_le_log hp hb
  rw [hl, log_exp] at hh
  unfold logLoss
  linarith

theorem real_aux_log_bound {x : ℝ} (hx : 0 ≤ x) (h : ∀ a ∈ terms, poly a.2 x ≠ 0) :
    1725/1000 ≤ x - logLoss terms x :=
  logarithmic_bound h (real_aux_bound hx)

theorem complex_aux_log_bound {x : ℝ} (hx : 0 ≤ x) (h : ∀ a ∈ absoluteTerms, poly a.2 x ≠ 0) :
    -340/1000 ≤ x - logLoss absoluteTerms x :=
  logarithmic_bound h (complex_aux_bound hx)

end Dobrowolski.Auxiliary
