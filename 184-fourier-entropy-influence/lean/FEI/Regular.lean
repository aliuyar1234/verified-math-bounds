module

public import FEI.RowBounds

/-! Regular comparison with a piecewise constant auxiliary empty mass.
F2 is valid for every positive mass, so no regularity of this choice
is required. Two polynomial inequalities replace the time mesh. -/
@[expose] public section
noncomputable section
namespace FEI
open Real Set

def comparisonMass (t : ℝ) : ℝ := if timeFrac t ≤ 1/5 then 1/2 else 1/4

namespace Row

private theorem w_lower {u v b₀ k₀ a₀ k₁ z : ℝ} (hz : 2 ≤ z) (hv : 0 < v)
    (hu : u ≤ a₀) (hb : v ≤ b₀) (hk : k₀ ≤ k₁)
    (hn : 0 ≤ (k₀ - a₀)*z - b₀) :
    ((k₀-a₀)*z-b₀)/(b₀*(z+1)) ≤ ((k₁-u)/v - 1/z)/(1+1/z) := by
  have hp := hv.trans_le hb
  have hz' : 0 < z := by linarith
  have hy : 0 ≤ k₀ - a₀ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (k₀-a₀)*z) hz'
  have he : (k₀-a₀)/b₀ ≤ (k₁-u)/v :=
    div_le_div₀ (by linarith) (by linarith) hv hb
  calc
    _ = ((k₀-a₀)/b₀ - 1/z)/(1+1/z) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub he le_rfl) (by positivity)

private theorem from_slack {x c d : ℝ} (hs : 0 ≤ slack x c d)
    (hz : 2 ≤ Z x) (hb : 0 < b x) :
    B x + c / Z x + num x / (b x*(Z x + 1)) * (B x + c/Z x + d - k x) ≤ K x := by
  have hp : 0 < Z x := by linarith
  have he : (K x - (B x + c / Z x + num x / (b x*(Z x + 1)) *
      (B x + c/Z x + d - k x))) * (b x*(Z x + 1)) = slack x c d := by
    unfold slack num
    field_simp
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (hs.trans he.ge) (by positivity))

private theorem estimate {t c d : ℝ} (ht : t ∈ interiorTime)
    (hc : 0 ≤ c) (hs : c+d ≤ 1.65)
    (hk : κ (comparisonMass t) ≤ c) (hd : charge (comparisonMass t) ≤ d)
    (hsl : 0 ≤ slack (timeFrac t) c d) :
    0 ≤ regularW t ∧
    let P₀ := drift t + κ (comparisonMass t)*regularGamma t
    P₀ + max (regularW t*(P₀+charge (comparisonMass t)-regularK t))
      (P₀+charge (comparisonMass t)-regularK t) ≤ K (timeFrac t) := by
  let x := timeFrac t
  have hl : 0 ≤ x := div_nonneg ht.1.le log2pos.le
  have hu : x ≤ 1 := (div_le_one log2pos).mpr ht.2
  obtain ⟨hz,hk₀,hk₁,ha,hb,hB,hK⟩ := boxes ht
  have hp : 0 < Z x := by change 0 < Z (timeFrac t); linarith
  have hv := (regular_pos ht).1
  have he : 0 < b x := hv.trans_le hb
  have hn := num_pos hl hu
  let w := num x / (b x*(Z x+1))
  have hw : w ≤ regularW t := w_lower hz hv ha hb hk₁ hn
  have hw₀ : 0 ≤ w := div_nonneg hn (by positivity)
  have hw₁ := hw₀.trans hw
  refine ⟨hw₁,?_⟩
  let P₀ := drift t + κ (comparisonMass t)*regularGamma t
  let P₁ := B x + c/Z x
  have hP : P₀ ≤ P₁ := by
    unfold P₀ P₁
    rw [show regularGamma t = 1/Z x from rfl,← mul_div_assoc,mul_one]
    exact add_le_add (drift_chord ht) (div_le_div_of_nonneg_right hk hp.le)
  have hP' : P₁ ≤ 2.223+c/2 :=
    add_le_add hB (div_le_div_of_nonneg_left hc (by norm_num) hz)
  have hL : P₁+d-k x ≤ 0 := by
    change 5.19 ≤ k x at hk₀
    linarith
  change P₀ + max (regularW t * (P₀ + charge (comparisonMass t) - regularK t))
      (P₀ + charge (comparisonMass t) - regularK t) ≤ K x
  rw [add_max]
  apply max_le
  · have H : P₀ + charge (comparisonMass t) - regularK t ≤ P₁ + d - k x :=
      sub_le_sub (add_le_add hP hd) hk₁
    apply le_trans _ (from_slack hsl hz he)
    exact add_le_add hP ((mul_le_mul_of_nonneg_left H hw₁).trans
      (mul_le_mul_of_nonpos_right hw hL))
  · change 5.19 ≤ k x at hk₀
    change k x ≤ regularK t at hk₁
    change 1.1 ≤ K x at hK
    linarith

theorem regular_estimate {t : ℝ} (ht : t ∈ interiorTime) :
    0 ≤ regularW t ∧
    let P₀ := drift t + κ (comparisonMass t)*regularGamma t
    P₀ + max (regularW t*(P₀+charge (comparisonMass t)-regularK t))
      (P₀+charge (comparisonMass t)-regularK t) ≤ K (timeFrac t) := by
  have hl : 0 ≤ timeFrac t := div_nonneg ht.1.le log2pos.le
  have hu : timeFrac t ≤ 1 := (div_le_one log2pos).mpr ht.2
  by_cases h : timeFrac t ≤ 1/5
  · have hh : comparisonMass t = 1/2 := ite_eq_left h
    exact estimate ht (by norm_num) (by norm_num) (hh.symm ▸ half.1) (hh.symm ▸ half.2)
      (first_pos hl h)
  · have hh : comparisonMass t = 1/4 := ite_eq_right h
    exact estimate ht (by norm_num) (by norm_num) (hh.symm ▸ quarter.1) (hh.symm ▸ quarter.2)
      (last_pos (le_of_not_ge h) hu)

end Row

private theorem regular_deriv (t : ℝ) : HasDerivAt regularK (Row.K (timeFrac t)) t := by
  have hx : HasDerivAt timeFrac (1/log 2) t := (hasDerivAt_id' t).div_const _
  have he := ((((hx.const_mul 11).div_const 10).const_add (15/2)).add
    (((((hx.const_sub 1).pow 5).const_sub 1)).const_mul (3/20))).mul_const (log 2)
  convert he using 1
  · rfl
  unfold Row.K
  norm_num
  have := log2pos
  field_simp
  ring

theorem regular_row : ScalarRow regularK regularGamma comparisonMass regularW := by
  refine ⟨fun t _ => (regular_deriv t).continuousAt.continuousWithinAt,?_,
    fun _ ht => (Row.regular_estimate ht).1,?_⟩
  · intro t _
    unfold comparisonMass
    split <;> norm_num
  · intro t ht
    exact ⟨_,(regular_deriv t).hasDerivWithinAt,(Row.regular_estimate ht).2⟩

end FEI
