import Dobrowolski.TailAnalysis

namespace Dobrowolski.PrimeCounting

open Real Polynomial OrbitDescent

noncomputable abbrev startT : ℝ := 1896/25
noncomputable abbrev inflation : ℝ := 1/startT^2
noncomputable abbrev firstB : ℝ := 17/20
noncomputable abbrev secondB : ℝ := 5/4

/-- Rational coefficients for one prefix over a range of log-log degrees. -/
structure PrefixBand (l h b : ℝ) where
  v : ℝ
  D : ℝ
  E : ℝ
  v_pos : 0 < v
  v_bound : v ≤ 2-(2*log l-log b)/l
  low_shift : 2 ≤ 2*log l-log b
  cap : log (b+inflation) ≤ 2*log l
  gain : D ≤ 2-(log l+14874/10000-log b-log v)/l
  gain_shift : 1 ≤ log l+14874/10000-log b-log v
  mass_shift : 1 ≤ log l-log (2*(b+inflation))+11417/10000
  mass : (h=0 ∧ 2 ≤ E) ∨ (0 < h ∧ 2-(log h-log (2*(b+inflation))+11417/10000)/h ≤ E)
  D_pos : 0 < D
  E_pos : 0 < E

private theorem prefix_band_bounds {l h b t y : ℝ} (p : PrefixBand l h b)
    (hl : 0 < l) (hly : l ≤ y) (hyh : h=0 ∨ y ≤ h) (hb : firstB ≤ b)
    (ht : startT ≤ t) (hty : log t=y-log y) :
    let n := ⌈b*t^2⌉₊
    b*t^2*y*p.D ≤ prefixLog n ∧ prefixWeight n ≤ 55/100*(b+inflation)^2*t^4*y*p.E := by
  let n := ⌈b*t^2⌉₊
  have ht₀ : 0 < t := by norm_num [startT] at ht; linarith
  have hb₀ : 0 < b := by norm_num [firstB] at hb; linarith
  have hy := hl.trans_le hly
  have hts : startT^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num [startT]) ht 2
  have hε : 1 ≤ inflation*t^2 := by
    change 1 ≤ (1/startT^2)*t^2
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num [startT]),one_mul]
    exact hts
  have hn := Nat.le_ceil (b*t^2)
  have hn' : (n:ℝ) ≤ (b+inflation)*t^2 := by
    have hu := (Nat.ceil_lt_add_one (mul_nonneg hb₀.le (sq_nonneg t))).le
    linarith only [hu,hε]
  have hsize : 4888 ≤ n := by
    have hh := mul_le_mul hb hts (by norm_num [startT]) hb₀.le
    change _ ≤ (n:ℝ) at hn
    have hv : (4888:ℝ) ≤ n := by
      have ha : (4888:ℝ) ≤ firstB*startT^2 := by norm_num [firstB,startT]
      exact ha.trans (hh.trans hn)
    exact_mod_cast hv
  obtain ⟨hlow,hupp⟩ := threshold_prefixes hsize
  have hE : 2-(log y-log (2*(b+inflation))+11417/10000)/y ≤ p.E := by
    rcases p.mass with ⟨_,he⟩ | ⟨hh,he⟩
    · have hpos : 0 ≤ log y-log (2*(b+inflation))+11417/10000 := by
        linarith [p.mass_shift,log_le_log hl hly]
      exact (sub_le_self _ (div_nonneg hpos hy.le)).trans he
    · have hyh' := hyh.resolve_left hh.ne'
      have hmon := shifted_log_ratio (C := -log (2*(b+inflation))+11417/10000) hy hyh'
        (by linarith [log_le_log hl hly,p.mass_shift])
      linear_combination hmon+he
  exact tail_prefix_shape ht₀ hl hly hb₀ (by positivity) hty hn hn' p.v_pos p.v_bound
    p.low_shift p.cap p.gain p.gain_shift hE p.D_pos.le p.E_pos.le hlow hupp

/-- The arithmetic inequality and the coarse mass used to bound log S. -/
structure TailCell (l h : ℝ) where
  first : PrefixBand l h firstB
  second : PrefixBand l h secondB
  log_mass :
    let g := firstB*first.D+secondB*second.D
    firstB+secondB+2*inflation+(g+1/startT)/startT ≤ 3
  margin :
    let g := firstB*first.D+secondB*second.D
    let a := g+1/startT
    let q := a^2+3*firstB+secondB+4*inflation
    let A := firstB+secondB+2*inflation+a/startT
    let B := 55/100*((firstB+inflation)^2*first.E+(secondB+inflation)^2*second.E)+a/(startT^3*l)
    (66190/100000)*A*B < g^2-q*(1+3/startT)/2

/-- One certified range supplies both nested prefixes and the multiplicity
at the original polynomial by rounding the normalized real parameters up. -/
theorem TailCell.bound {l h x L : ℝ} (c : TailCell l h) (hl : 3 ≤ l)
    (hx : 466 ≤ x) (hly : l ≤ log x) (hyh : h=0 ∨ log x ≤ h) (hL : 0 ≤ L)
    (hd : ∀ s t k : ℕ, s ≤ t → 0 < k →
      2*k*(prefixLog s+prefixLog t)-((k:ℝ)^2+3*s+t)*(x+log (k+s+t:ℝ)) ≤
        2*(k+s+t:ℝ)*(k+prefixWeight s+prefixWeight t)*L) :
    (66190/100000:ℝ) < (x/log x)^3*L := by
  let y := log x
  let t := x/y
  have ⟨_,hstart,hty⟩ := start_variables hx
  have hl₀ : 0 < l := by linarith
  have hy := hl₀.trans_le hly
  have ht : startT ≤ t := hstart
  have ht₀ : 0 < t := (by norm_num [startT] : 0 < startT).trans_le ht
  have hx' : x=t*y := (div_mul_cancel₀ _ hy.ne').symm
  let n := ⌈firstB*t^2⌉₊
  let m := ⌈secondB*t^2⌉₊
  let g := firstB*c.first.D+secondB*c.second.D
  let a := g+1/startT
  let k := ⌈g*t⌉₊
  let q := a^2+3*firstB+secondB+4*inflation
  let A := firstB+secondB+2*inflation+a/startT
  let B := 55/100*((firstB+inflation)^2*c.first.E+(secondB+inflation)^2*c.second.E)+a/(startT^3*l)
  have hg : 0 < g := add_pos (mul_pos (by norm_num [firstB]) c.first.D_pos)
    (mul_pos (by norm_num [secondB]) c.second.D_pos)
  have ha : 0 < a := add_pos hg (by norm_num [startT])
  have hk := Nat.le_ceil (g*t)
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (mul_pos hg ht₀)
  have hnm : n ≤ m := Nat.ceil_mono (mul_le_mul_of_nonneg_right (by norm_num [firstB,secondB]) (sq_nonneg t))
  have hpow (j : ℕ) : startT^j ≤ t^j := pow_le_pow_left₀ (by norm_num [startT]) ht _
  have he (j : ℕ) : 1 ≤ (1/startT^j)*t^j := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < startT^j),one_mul]
    exact hpow j
  have hκ : (k:ℝ) ≤ a*t := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hg.le ht₀.le)).le
    have h' := he 1
    simp only [pow_one] at h'
    change _ ≤ (g+1/startT)*t
    linarith only [h,h']
  have hu (b : ℝ) (hb : 0 ≤ b) : (⌈b*t^2⌉₊:ℝ) ≤ (b+inflation)*t^2 := by
    have hh := (Nat.ceil_lt_add_one (mul_nonneg hb (sq_nonneg t))).le
    change _ ≤ (b+1/startT^2)*t^2
    linarith only [hh,he 2]
  have hn : (n:ℝ) ≤ (firstB+inflation)*t^2 := hu _ (by norm_num [firstB])
  have hm : (m:ℝ) ≤ (secondB+inflation)*t^2 := hu _ (by norm_num [secondB])
  have hkp : a*t ≤ (a/startT)*t^2 := by
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ a*t/startT by positivity)
    have h0 : startT ≠ 0 := by norm_num [startT]
    field_simp at hh ⊢
    nlinarith only [hh]
  have hS : (k:ℝ)+n+m ≤ A*t^2 := by
    change _ ≤ (firstB+secondB+2*inflation+a/startT)*t^2
    linear_combination hκ+hkp+hn+hm
  have hQ : (k:ℝ)^2+3*n+m ≤ q*t^2 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hκ 2
    dsimp [q]
    linarith only [hh,hn,hm]
  have hpre₁ := prefix_band_bounds c.first hl₀ hly hyh (le_refl _) ht hty
  have hpre₂ := prefix_band_bounds c.second hl₀ hly hyh (by norm_num [firstB,secondB]) ht hty
  change firstB*t^2*y*c.first.D ≤ prefixLog n ∧ _ at hpre₁
  change secondB*t^2*y*c.second.D ≤ prefixLog m ∧ _ at hpre₂
  have hθ : g*t^2*y ≤ prefixLog n+prefixLog m := by dsimp [g]; linarith only [hpre₁.1,hpre₂.1]
  have hkH : a*t ≤ (a/(startT^3*l))*t^4*y := by
    have ht3 := hpow 3
    have hh := mul_le_mul ht3 hly hl₀.le (pow_nonneg ht₀.le 3)
    have h₀ : 0 < startT^3*l := by positivity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ h₀]
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha.le ht₀.le)]
  have hH : (k:ℝ)+prefixWeight n+prefixWeight m ≤ B*t^4*y := by
    dsimp [B]
    linarith only [hκ,hkH,hpre₁.2,hpre₂.2]
  have hS₀ : 0 < (k:ℝ)+n+m := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk₀
    positivity
  have hlog : log ((k:ℝ)+n+m) ≤ 3*y := by
    have hh := log_le_log hS₀ (hS.trans (mul_le_mul_of_nonneg_right c.log_mass (sq_nonneg t)))
    rw [log_mul (by norm_num) (pow_ne_zero _ ht₀.ne'),log_pow,hty] at hh
    have hly₀ : 0 ≤ log y := log_nonneg (by linarith)
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,hly,hl,hly₀,log_three_lt_d9]
  have hweight (u : ℕ) : 0 ≤ prefixWeight u := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hH₀ : 0 ≤ (k:ℝ)+prefixWeight n+prefixWeight m :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _) (hweight n)) (hweight m)
  have hB : 0 ≤ B := by dsimp [B]; have := c.first.E_pos; have := c.second.E_pos; positivity
  exact normalized_two_step ht₀ hy hL hx' (by norm_num [startT]) ht hg.le (by dsimp [q]; positivity)
    (by positivity) hH₀ (by dsimp [A]; positivity) hB hk hθ hS hQ hH hlog (hd n m k hnm hk₀) c.margin

end Dobrowolski.PrimeCounting
