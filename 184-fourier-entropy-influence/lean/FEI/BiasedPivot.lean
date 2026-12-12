module

public import FEI.ModeTaylor
public import FEI.ModeConcave
public import FEI.PivotCurve
public import FEI.PivotMono
public import FEI.AxisPivot

/-! The high-influence alternative for both transfer comparisons.
We choose the tangent using the absolute singleton coefficient, raised
to the cutoff if necessary. This works even at pivot probability one. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Cube Finset
variable {a : Cube}

private theorem singleton_tangent {x a : ℝ} (ha : 0 < a) :
    -G x ≤ a^2 - x^2 - x^2*log (a^2) := by
  by_cases hx : x = 0
  · simpa [hx,G] using sq_nonneg a
  have hp := sq_pos_of_ne_zero hx
  have h := log_le_sub_one_of_pos (div_pos (pow_pos ha 2) hp)
  rw [log_div (by positivity) hp.ne'] at h
  have e := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at e
  unfold G
  linarith only [e]

private theorem singleton_charge {x a y ρ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hy : 1 < y) (hay : a*y^2 = 1) (hx : x^2 ≤ a^2) (hρ : a ≤ ρ) :
    -G x ≤ 4*log y/(y^2-1) * (ρ-x^2) := by
  let s := 4*log y/(y^2-1)
  have hy' : 0 < y := by linarith
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (by norm_num) (log_pos hy).le) (by nlinarith)
  have hid : (1-a)*s = -a * log (a^2) := by
    have h := congrArg log hay
    rw [log_mul ha.ne' (by positivity),log_pow,log_one] at h
    push_cast at h
    rw [show 1-a = a*(y^2-1) by linarith only [hay],mul_assoc,log_pow]
    push_cast
    unfold s
    rw [mul_div_cancel₀ _ (show y^2-1 ≠ 0 by nlinarith)]
    linarith only [congrArg (fun z => a*z) h]
  have hs' : 1+log (a^2) ≤ s := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
    rw [hid]
    linarith only [log_le_sub_one_of_pos (pow_pos ha 2),show a^2 ≤ a by nlinarith]
  change -G x ≤ s * (ρ-x^2)
  linarith only [singleton_tangent (x := x) ha,congrArg (fun z => a*z) hid,
    mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hx),mul_le_mul_of_nonneg_left hρ hs]

private theorem pivot_ratio {x ρ u : ℝ} (hx : |x| ≤ ρ) (hr : ρ ≤ 1) (hu : 1 < u)
    (hp : 1 ≤ ρ*u^2) :
    ∃ y : ℝ, 1 < y ∧ y ≤ u ∧ 0 ≤ ρ-x^2 ∧ 1-ρ ≤ y^2*(ρ-x^2) ∧
      -G x ≤ 4*log y/(y^2-1) * (ρ-x^2) := by
  rcases (hx.trans hr).eq_or_lt with he|he
  · have hρ : ρ = 1 := by linarith
    have hx' : x^2 = 1 := by rw [← sq_abs,he,one_pow]
    exact ⟨u,hu,le_rfl,by simp [G,hρ,hx']⟩
  let a := max (1/u^2) |x|
  have hu' : 0 < u := by linarith
  have ha : 0 < a := lt_max_of_lt_left (by positivity)
  have ha' : a < 1 := max_lt ((div_lt_one (by positivity)).mpr (by nlinarith)) he
  have hρ : a ≤ ρ := max_le ((div_le_iff₀ (by positivity)).mpr hp) hx
  have hx' : x^2 ≤ a^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  let y := √(1/a)
  have hy₂ : y^2 = 1/a := sq_sqrt (by positivity)
  have hay : a*y^2 = 1 := by rw [hy₂,mul_one_div_cancel ha.ne']
  have hy₀ : 0 ≤ y := sqrt_nonneg _
  have hy : 1 < y := by nlinarith only [hy₀,hy₂,(one_lt_div ha).mpr ha']
  have hly : y ≤ u := by
    have h := (div_le_iff₀ (show 0 < u^2 by positivity)).mp
      (show 1/u^2 ≤ a from le_max_left _ _)
    have h' : y^2 ≤ u^2 := by rw [hy₂,div_le_iff₀ ha,mul_comm]; exact h
    nlinarith
  refine ⟨y,hy,hly,by nlinarith,?_,singleton_charge ha ha' hy hay hx' hρ⟩
  linarith only [hρ,mul_le_mul_of_nonneg_left hx' (sq_nonneg y),
    mul_le_mul_of_nonneg_left hρ (sq_nonneg y),hay,congrArg (fun z => a*z) hay]

private theorem biased_drop {t u k : ℝ} (ht : t ∈ interiorTime) (hu : 46/25 ≤ u)
    (hk : (15/2 + 11*timeFrac t/10)*log 2 ≤ k)
    (he : 4*log u/(u^2-1)+modeUpper (exp t - 1) u ≤ k)
    (x : Bias) (p : Law a) {l h : Fn a} (hl : Boolean l) (hh : Boolean h)
    (hm : |2*x.val-1| ≤ exp t - 1) (hx : 0 < x.val) (hx' : x.val < 1)
    (hp : 1 ≤ pivotMass p l h * u^2) :
    nats (x,p) (mux l h) - ((1-x.val)*nats p l + x.val*nats p h) ≤ k * J x p l h := by
  have hr : pivotMass p l h ≤ 1 := by
    rw [← sub_nonneg,← mid_mass p hl hh]
    exact sum_nonneg (fun _ _ => P_nn _ _ _)
  obtain ⟨y,hy,hyu,hn,hmid,hs⟩ :=
    pivot_ratio (pivot_mean_le p hl hh) hr (show 1 < u by linarith) hp
  have ha : |2*x.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  obtain ⟨c,d,hd,htan,hline⟩ := mode_tangent (abs_nonneg _) ha hy.le
  apply pivot_inequality p hl hh (mode_support hx hx' hd hline) hd
  have hc : 4*log y/(y^2-1)+(c+d*y^2) ≤ k := by
    rw [htan]
    exact (add_le_add le_rfl (mode_upper (by rw [abs_abs]; exact ha) hy.le)).trans
      (pivot_mono ht hy hyu (abs_nonneg _) hm hu hk he)
  linarith only [hs,mul_le_mul_of_nonneg_left hmid hd,mul_le_mul_of_nonneg_right hc hn]

theorem general_pivot {f : Fn a} (hf : Boolean f) {q : Law a} (hq : OpenLaw a q)
    {C : ℝ} (hc : 15/2 ≤ C) : Pivot (flow a q) f (generalK C) generalGamma := by
  let u := fun t => 46/25 + 5*timeFrac t/2
  have hu (t : ℝ) (ht : t ∈ interiorTime) : 46/25 ≤ u t := by
    unfold u
    linarith only [show 0 ≤ timeFrac t from div_nonneg ht.1.le log2pos.le]
  refine flow_pivot hf hq (u := u) (fun t ht => by linarith only [hu t ht])
    (fun _ _ => rfl) ?_
  intro t ht b x p l h
  refine biased_drop ht (hu t ht) ?_ (general_endpoint hc ht) x p
  let z := timeFrac t
  have hl : 0 ≤ z := div_nonneg ht.1.le log2pos.le
  have hr : z ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hp : 0 ≤ z*(1-z)*(3/20-z/25) := mul_nonneg
    (mul_nonneg hl (sub_nonneg.mpr hr)) (by linarith)
  change (15/2 + 11*z/10)*log 2 ≤ (C+17*z/8+z*(1-z)*(3/20-z/25))*log 2
  exact mul_le_mul_of_nonneg_right (by linarith) log2pos.le

theorem regular_pivot {f : Fn a} (hf : Boolean f) {q : Law a} (hq : OpenLaw a q) :
    Pivot (flow a q) f regularK regularGamma := by
  let u := fun t => 46/25 + 2*timeFrac t - (timeFrac t)^2 + (timeFrac t)^3/2
  have hu (t : ℝ) (ht : t ∈ interiorTime) : 46/25 ≤ u t := by
    have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
    have hr : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
    unfold u
    nlinarith [show 0 ≤ (timeFrac t)^3 by positivity]
  refine flow_pivot hf hq (u := u) (fun t ht => by linarith only [hu t ht])
    (fun _ _ => rfl) ?_
  intro t ht b x p l h
  refine biased_drop ht (hu t ht) ?_ (regular_endpoint ht) x p
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hr : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  have hp : 0 ≤ 1-(1-timeFrac t)^5 :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) log2pos.le

end FEI
