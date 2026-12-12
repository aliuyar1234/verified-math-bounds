module

public import FEI.Comparison

/-! Conditional comparison theorems for §7.2. The analytic input (F3),
the high-influence step and the scalar estimates are explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real Set
open scoped Classical
variable {a : Cube}

def nats (q : Law a) (f : Fn a) := Hplus q f * log 2
def drift (t : ℝ) := 2 + 2/9*(2*exp (-t)-1)
def Fpath (p : ℝ → Law a) (f : Fn a) (r : Pins a) (t : ℝ) :=
  nats (p t) (restrict f r)
def Dpath (p : ℝ → Law a) (f : Fn a) (r : Pins a) (t : ℝ) :=
  Delta (p t) (restrict f r)
def Vpath (p : ℝ → Law a) (f : Fn a) (r : Pins a) (t : ℝ) :=
  V (p t) (restrict f r)

/-- The jump operator may be any linear combination of losses to smaller
restrictions which is nonnegative at a positive maximum. -/
structure Jump (a : Cube) (r : Pins a) where
  op : (Pins a → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ Y : Pins a → ℝ, 0 < Y r → (∀ s, free a s < free a r → Y s ≤ 0) → 0 ≤ op Y

structure LocalLoss (p : ℝ → Law a) (f : Fn a) (r : Pins a) (t : ℝ) where
  jump : Jump a r
  dF : ℝ
  dD : ℝ
  dV : ℝ
  hF : HasDerivWithinAt (Fpath p f r) dF (Iio t) t
  hD : HasDerivWithinAt (Dpath p f r) dD (Iio t) t
  hV : HasDerivWithinAt (Vpath p f r) dV (Iio t) t
  entropy : dF + jump.op (fun s => Fpath p f s t) ≤ T (p t) (restrict f r) +
    drift t * (Dpath p f r t + W (p t) (restrict f r))
  deficit : dD + jump.op (fun s => Dpath p f s t) =
    Dpath p f r t + W (p t) (restrict f r)
  variance : dV + jump.op (fun s => Vpath p f s t) = R (p t) (restrict f r)

structure Motion (p : ℝ → Law a) (f : Fn a) : Prop where
  start : p 0 = fair a
  cf : ∀ r, ContinuousOn (Fpath p f r) interval
  cd : ∀ r, ContinuousOn (Dpath p f r) interval
  cv : ∀ r, ContinuousOn (Vpath p f r) interval
  loss : ∀ r t, t ∈ interiorTime → Nonempty (LocalLoss p f r t)

/-- The comparison inequalities on the last line of (F4). -/
structure ScalarRow (k γ A w : ℝ → ℝ) : Prop where
  cont : ContinuousOn k interval
  pos : ∀ t ∈ interiorTime, 0 < A t
  low : ∀ t ∈ interiorTime, 0 ≤ w t
  step : ∀ t ∈ interiorTime, ∃ d, HasDerivWithinAt k d (Iio t) t ∧
    let P₀ := drift t + κ (A t) * γ t
    P₀ + max (w t * (P₀ + charge (A t) - k t)) (P₀ + charge (A t) - k t) ≤ d

def Pivot (p : ℝ → Law a) (f : Fn a) (k γ : ℝ → ℝ) :=
  ∀ r t, t ∈ interiorTime →
    (∀ s, free a s < free a r → Fpath p f s t ≤ k t * Dpath p f s t) →
    γ t * (Dpath p f r t + W (p t) (restrict f r)) < R (p t) (restrict f r) →
    Fpath p f r t ≤ k t * Dpath p f r t

theorem kappa_nn {A : ℝ} (ha : 0 < A) : 0 ≤ κ A := by
  have hp : 0 < 1+1/A := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+A by positivity)
  have hz : (1+A)*(1+1/A)⁻¹ = A := by field_simp; ring
  rw [mul_sub,mul_one,hz] at he
  unfold κ
  linarith only [he]

private theorem rhs_control {δ z e k' P₀ w : ℝ}
    (hδ : 0 ≤ δ) (hw : w * δ ≤ z) (hu : z ≤ δ)
    (hk : P₀ + max (w*e) e ≤ k') : P₀ * δ + e * z ≤ k' * δ := by
  rcases le_total 0 e with h|h
  · have hh := (add_le_add le_rfl (le_max_right _ _)).trans hk
    linarith only [mul_le_mul_of_nonneg_right hh hδ,mul_le_mul_of_nonneg_left hu h]
  · have hh := (add_le_add le_rfl (le_max_left _ _)).trans hk
    linarith only [mul_le_mul_of_nonneg_right hh hδ,mul_le_mul_of_nonpos_left hw h]

private theorem row_algebra {F δ z r k k' B g c d w L : ℝ}
    (hδ : 0 ≤ δ) (hw : w * δ ≤ z) (hu : z ≤ δ) (hc : 0 ≤ c)
    (hr : r ≤ g * (δ + z))
    (hk : B+c*g + max (w*(B+c*g+d-k)) (B+c*g+d-k) ≤ k')
    (hl : L ≤ F + c*r + d*z + B*(δ+z)) :
    L - k'*δ - k*(δ+z) ≤ F - k*δ := by
  have H := rhs_control hδ hw hu hk
  linarith only [H,hl,mul_le_mul_of_nonneg_left hr hc]

theorem compare_row {p : ℝ → Law a} {f : Fn a} {k γ A w : ℝ → ℝ}
    (hf : Boolean f) (hm : Motion p f) (hs : ScalarRow k γ A w) (hp : Pivot p f k γ)
    (h₀ : ∀ r, Fpath p f r 0 ≤ k 0 * Dpath p f r 0)
    (hw : ∀ r t, t ∈ interiorTime → k t * Dpath p f r t < Fpath p f r t →
      R (p t) (restrict f r) ≤ γ t * (Dpath p f r t + W (p t) (restrict f r)) →
      w t * Dpath p f r t ≤ W (p t) (restrict f r)) :
    ∀ r t, t ∈ interval → Fpath p f r t ≤ k t * Dpath p f r t := by
  let Y := fun r t => Fpath p f r t - k t * Dpath p f r t
  suffices hh : ∀ r t, t ∈ interval → Y r t ≤ 0 from fun r t h => sub_nonpos.mp (hh r t h)
  apply restriction_comparison (a := a) Y (fun r => sub_nonpos.mpr (h₀ r))
    (fun r => (hm.cf r).sub (hs.cont.mul (hm.cd r)))
  intro r t ht hY ih
  have hgt := sub_pos.mp hY
  have hr := le_of_not_gt fun h => (not_lt.mpr
    (hp r t ht (fun s hs => sub_nonpos.mp (ih s hs)) h)) hgt
  obtain ⟨L⟩ := hm.loss r t ht
  obtain ⟨dk,hd,hk⟩ := hs.step t ht
  refine ⟨_, L.hF.sub (hd.mul L.hD), ?_⟩
  have hj := L.jump.pos (fun s => Y s t) hY ih
  have hj' : 0 ≤ L.jump.op (fun s => Fpath p f s t) -
      k t * L.jump.op (fun s => Dpath p f s t) := by
    change 0 ≤ L.jump.op ((fun s => Fpath p f s t) - k t • (fun s => Dpath p f s t)) at hj
    simpa only [map_sub,map_smul,smul_eq_mul] using hj
  have hfr := hf.restrict r
  have hc := pair_entropy (p t) hfr (hs.pos t ht)
  have hL := L.entropy.trans (add_le_add_left hc _)
  have hb := row_algebra (δ := Dpath p f r t) (F := Fpath p f r t) (delta_nonneg (p t) hfr)
    (hw r t ht hgt hr) (weight_bounds (p t) hfr).2.2.2
    (kappa_nn (hs.pos t ht)) hr hk hL
  unfold Y
  linarith only [hb,hj',congrArg (fun x => k t * x) L.deficit]

end FEI
