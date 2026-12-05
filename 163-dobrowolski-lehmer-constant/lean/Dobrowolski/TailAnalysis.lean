import Dobrowolski.TwoStep
import Dobrowolski.Certificates.LogIntervals

namespace Dobrowolski.PrimeCounting

open Real Certificates

private theorem threshold_logs :
    849/100 ≤ log 4888 ∧ log 4888 ≤ 85/10 ∧ log (85/10) ≤ 2141/1000 ∧ log (1247/1000) ≤ 22079/100000 := by
  have a := reduced_log_interval (x := 4888) (u := 611/512) (e := 12) (k := 6)
    (by norm_num) (by norm_num) (by norm_num)
  have b := reduced_log_interval (x := 85/10) (u := 17/16) (e := 3) (k := 6)
    (by norm_num) (by norm_num) (by norm_num)
  have c := reduced_log_interval (x := 1247/1000) (u := 1247/1000) (e := 0) (k := 6)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at a b c
  exact ⟨by linarith [a.1],by linarith [a.2],by linarith [b.2],by linarith [c.2]⟩

private theorem threshold_decay {s : ℝ} (hs : 4888 ≤ s) :
    log (log s)/sqrt s ≤ (2141/1000)/69 ∧
    log s/s + 1/2*(log (log s)/s) ≤ (85/10+1/2*(2141/1000))/4888 := by
  let a : ℝ := 4888
  let V := log s
  let A := log a
  obtain ⟨hal,hau,hlu,_⟩ := threshold_logs
  have ha : 0 < a := by norm_num [a]
  have hsp := ha.trans_le hs
  have hA : 8 ≤ A := by dsimp [A,a]; linarith
  have hA0 : 0 < A := by linarith
  have hAV : A ≤ V := log_le_log ha hs
  have hV0 := hA0.trans_le hAV
  have hlA : 0 ≤ log A := log_nonneg (by linarith)
  have hlV : 0 ≤ log V := log_nonneg (by linarith)
  have h69 : 69 ≤ sqrt a := (le_sqrt (by norm_num) ha.le).mpr (by norm_num [a])
  have hsqrt := sqrt_le_sqrt hs
  have ha' := sqrt_pos.mpr ha
  have hs' := sqrt_pos.mpr hsp
  have hmono := log_div_self_antitoneOn (show exp 1 ≤ A by linarith [exp_one_lt_three])
    (show exp 1 ≤ V by linarith [exp_one_lt_three]) hAV
  have hrad := log_div_self_antitoneOn (show exp 1 ≤ sqrt a by linarith [exp_one_lt_three])
    (show exp 1 ≤ sqrt s by linarith [exp_one_lt_three]) hsqrt
  change log (sqrt s)/sqrt s ≤ log (sqrt a)/sqrt a at hrad
  change log V/V ≤ log A/A at hmono
  rw [log_sqrt hsp.le,log_sqrt ha.le] at hrad
  have hrad' : V/sqrt s ≤ A/sqrt a := by
    change (V/2)/sqrt s ≤ (A/2)/sqrt a at hrad
    linear_combination 2*hrad
  have H := mul_le_mul hmono hrad' (div_nonneg hV0.le hs'.le) (div_nonneg hlA hA0.le)
  rw [div_mul_div_cancel₀ hV0.ne',div_mul_div_cancel₀ hA0.ne'] at H
  have hlau : log A ≤ 2141/1000 := (log_le_log hA0 hau).trans hlu
  refine ⟨H.trans (div_le_div₀ (by norm_num) hlau (by norm_num) h69),?_⟩
  have hr := div_le_div₀ (div_nonneg hA0.le ha'.le) hrad' ha' hsqrt
  have hr' := div_le_div₀ (div_nonneg hlA ha'.le) H ha' hsqrt
  rw [div_div,div_div,Real.mul_self_sqrt hsp.le,Real.mul_self_sqrt ha.le] at hr hr'
  have H₁ := hr.trans (div_le_div_of_nonneg_right hau ha.le)
  have H₂ := hr'.trans (div_le_div_of_nonneg_right hlau ha.le)
  dsimp only [V,A,a] at H₁ H₂
  linarith

/-- Uniform prime-prefix estimates for the tail starting at log degree 466. -/
theorem threshold_prefixes {s : ℕ} (hs : 4888 ≤ s) :
    let V := log (s:ℝ)
    s*(V+log V-14874/10000) ≤ prefixLog s ∧
      prefixWeight s ≤ 55/100*s^2*(V+log V-11417/10000) := by
  let V := log (s:ℝ)
  have hs' : (4888:ℝ) ≤ s := by exact_mod_cast hs
  have hsp : 0 < (s:ℝ) := by linarith
  have hV : 849/100 ≤ V := threshold_logs.1.trans (log_le_log (by norm_num) hs')
  have hdec := threshold_decay hs'
  have hfrac : 2/V ≤ 2/(849/100:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hV
  have hc : 1+log (1247/1000)+2/V+log V/sqrt s ≤ 14874/10000 := by
    have hh : log V/sqrt s ≤ (2141/1000)/69 := hdec.1
    linarith only [threshold_logs.2.2.2,hh,hfrac]
  have h₁ := prefix_log_bound (s := s) (by omega)
  have h₂ := prefix_weight_bound (s := s) (by omega)
  change _ ∧ prefixWeight s ≤ 55/100*(s:ℝ)^2*(V+log V-11417/10000)
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hc (V+log V)) hsp.le).trans h₁
  · apply h₂.trans
    have H := hdec.2
    change V/s+1/2*(log V/s) ≤ _ at H
    have hlin : V+1/2*log V ≤ ((85/10+1/2*(2141/1000))/4888)*(s:ℝ) := by
      apply (div_le_iff₀ hsp).mp
      simpa only [add_div,mul_div_assoc] using H
    have hconst : (4888:ℝ)^2 ≤ (s:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hs' 2
    change _*(V+log V-115/100)+_*(V+1/2*log V)+_ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hlin hsp.le,hconst]

/-- Shifted log-over-x decreases once its numerator reaches one. -/
theorem shifted_log_ratio {a y C : ℝ} (ha : 0 < a) (hay : a ≤ y) (hc : 1 ≤ log a+C) :
    (log y+C)/y ≤ (log a+C)/a := by
  have hy := ha.trans_le hay
  have ht := log_le_sub_one_of_pos (div_pos hy ha)
  rw [log_div hy.ne' ha.ne'] at ht
  have hh : (log y-log a+1)*a ≤ y := (le_div_iff₀ ha).mp (by linarith)
  apply (div_le_div_iff₀ hy ha).mpr
  nlinarith only [hh,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hay)]

/-- Translate bounds on a prime prefix into the normalized logarithmic
and weighted sums used in a cell of the two-step tail. -/
theorem tail_prefix_shape {y t l b B v D E : ℝ} {n : ℕ}
    (ht : 0 < t) (hl : 0 < l) (hly : l ≤ y) (hb : 0 < b) (hB : 0 < B)
    (hty : log t=y-log y) (hn : b*t^2 ≤ n) (hn' : (n:ℝ) ≤ B*t^2)
    (hv : 0 < v) (hv' : v ≤ 2-(2*log l-log b)/l) (hvb : 2 ≤ 2*log l-log b)
    (hB' : log B ≤ 2*log l) (hD : D ≤ 2-(log l+14874/10000-log b-log v)/l)
    (hmono : 1 ≤ log l+14874/10000-log b-log v)
    (hE : 2-(log y-log (2*B)+11417/10000)/y ≤ E) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E)
    (h₁ : n*(log n+log (log n)-14874/10000) ≤ prefixLog n)
    (h₂ : prefixWeight n ≤ 55/100*n^2*(log n+log (log n)-11417/10000)) :
    b*t^2*y*D ≤ prefixLog n ∧ prefixWeight n ≤ 55/100*B^2*t^4*y*E := by
  let V := log n
  have hy := hl.trans_le hly
  have hn₀ : 0 < (n:ℝ) := (mul_pos hb (sq_pos_of_pos ht)).trans_le hn
  have hlow := log_le_log (mul_pos hb (sq_pos_of_pos ht)) hn
  have hupp := log_le_log hn₀ hn'
  rw [log_mul hb.ne' (pow_ne_zero _ ht.ne'),log_pow,hty] at hlow
  rw [log_mul hB.ne' (pow_ne_zero _ ht.ne'),log_pow,hty] at hupp
  change _ ≤ V at hlow
  change V ≤ _ at hupp
  have ht₀ := shifted_log_ratio (C := -(log b/2)) hl hly (by linarith)
  have he₀ : (2*log y-log b)/y ≤ (2*log l-log b)/l := by linear_combination 2*ht₀
  have hcut : (2*log y-log b)/y ≤ 2-v := by linarith
  rw [div_le_iff₀ hy] at hcut
  have hvV : y*v ≤ V := by norm_num only [Nat.cast_ofNat] at hlow; linarith
  have hV : 0 < V := (mul_pos hy hv).trans_le hvV
  have hLL := log_le_log (mul_pos hy hv) hvV
  rw [log_mul hy.ne' hv.ne'] at hLL
  have ht₁ := shifted_log_ratio (C := 14874/10000-log b-log v) hl hly (by linarith)
  have he₁ : (log y+14874/10000-log b-log v)/y ≤ 2-D := by
    linear_combination ht₁+hD
  rw [div_le_iff₀ hy] at he₁
  have hDL : y*D ≤ V+log V-14874/10000 := by norm_num only [Nat.cast_ofNat] at hlow; linarith
  have hVup : V ≤ 2*y := by
    norm_num only [Nat.cast_ofNat] at hupp
    linarith [log_le_log hl hly]
  have hLU := log_le_log hV hVup
  rw [log_mul (by norm_num) hy.ne'] at hLU
  have he₂ : (2-E) ≤ (log y-log (2*B)+11417/10000)/y := by linarith only [hE]
  rw [le_div_iff₀ hy,log_mul (by norm_num) hB.ne'] at he₂
  have hEL : V+log V-11417/10000 ≤ y*E := by norm_num only [Nat.cast_ofNat] at hupp; linarith
  constructor
  · apply le_trans _ h₁
    exact (by rw [mul_assoc]; exact mul_le_mul hn hDL (mul_nonneg hy.le hD₀) hn₀.le)
  · apply h₂.trans
    have hh := mul_le_mul_of_nonneg_left hEL (show 0 ≤ 55/100*(n:ℝ)^2 by positivity)
    have hsq := pow_le_pow_left₀ hn₀.le hn' 2
    have hh' := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (55/100:ℝ)*(y*E) by positivity)
    change 55/100*(n:ℝ)^2*(V+log V-11417/10000) ≤ _
    nlinarith only [hh,hh']

/-- Cancel the common scaling factor in a two-step determinant estimate. -/
theorem normalized_two_step {t y x L k S Q H θ g q A B t₀ C : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hL : 0 ≤ L) (hx : x=t*y)
    (ht₀ : 0 < t₀) (hbase : t₀ ≤ t) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : g*t ≤ k) (hθ : g*t^2*y ≤ θ) (hm : S ≤ A*t^2)
    (hquad : Q ≤ q*t^2) (hmass : H ≤ B*t^4*y) (hlog : log S ≤ 3*y)
    (hdet : 2*k*θ-Q*(x+log S) ≤ 2*S*H*L)
    (hnum : C*A*B < g^2-q*(1+3/t₀)/2) :
    C < t^3*L := by
  have htpos : 0 < t^3*y := mul_pos (pow_pos ht _) hy
  have hθ' := mul_le_mul hk hθ (by positivity) (by linarith [mul_nonneg hg ht.le])
  have hs₁ := mul_le_mul_of_nonneg_left (add_le_add_left hlog x) hQ
  rw [hx] at hs₁ hdet
  have hu₀ : t+3 ≤ t*(1+3/t₀) := by
    have hh := (le_div_iff₀ ht₀).mpr (show 1*t₀ ≤ t by linarith)
    linear_combination 3*hh
  have hq₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu₀ hy.le) (mul_nonneg hq (sq_nonneg t))
  have hq₂ := mul_le_mul_of_nonneg_right hquad (show 0 ≤ (t+3)*y by positivity)
  have hc : Q*(t*y+log S) ≤ (q*(1+3/t₀))*(t^3*y) := by
    linear_combination hs₁+hq₂+hq₁
  have hden := mul_le_mul hm hmass hH (mul_nonneg hA (sq_nonneg t))
  have hd := mul_le_mul_of_nonneg_right hden hL
  have hnorm : (g^2-q*(1+3/t₀)/2)*(t^3*y) ≤ (A*B*(t^3*L))*(t^3*y) := by
    linear_combination hθ'+hc/2+hdet/2+hd
  have h := (mul_le_mul_iff_left₀ htpos).mp hnorm
  by_contra! hsmall
  have he := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hA hB)
  linarith only [h,he,hnum]

/-- At the nominal start both normalized variables clear the rational
thresholds used by the numerical cells. -/
theorem start_variables {x : ℝ} (hx : 466 ≤ x) :
    6144/1000 ≤ log x ∧ 1896/25 ≤ x/log x ∧ log (x/log x)=log x-log (log x) := by
  have hr := reduced_log_interval (x := 466) (u := 233/128) (e := 8) (k := 8)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [logCenter,logError,Finset.sum_range_succ] at hr
  have h₀ : 6144/1000 ≤ log 466 := by linarith [hr.1]
  have h₁ : 1896/25*log 466 ≤ 466 := by linarith [hr.2]
  have hx₀ : 0 < x := by linarith
  have hy := h₀.trans (log_le_log (by norm_num) hx)
  have hL : 0 < log x := by linarith
  have hmon := log_div_self_antitoneOn (show exp 1 ≤ 466 by linarith [exp_one_lt_three])
    (show exp 1 ≤ x by linarith [exp_one_lt_three]) hx
  change log x/x ≤ log 466/466 at hmon
  rw [div_le_div_iff₀ hx₀ (by norm_num)] at hmon
  refine ⟨hy,(le_div_iff₀ hL).mpr ?_,log_div hx₀.ne' hL.ne'⟩
  nlinarith only [hmon,mul_le_mul_of_nonneg_right h₁ hx₀.le]

end Dobrowolski.PrimeCounting
