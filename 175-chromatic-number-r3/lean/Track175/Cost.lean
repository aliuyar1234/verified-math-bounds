module

public import Track175.ShellTrace
public import Track175.ResidualTrace

@[expose] public section

/-! The occupied-shell spectral cost of the actual witness. -/
noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Bessel Record Triangle
set_option maxHeartbeats 850000

variable {A : Set Torus} {p : ℝ}

def allowanceAt (p : ℝ) (A : Set Torus) (l : ℕ) :=
  trace 19 (parityMatrix l) (full p A l) + diagCost (occ p A l) + linkTotal (occ p A l) l +
    (if l = 0 then covarCost p A + backgroundCost p A else 0)

def chargeAt (p : ℝ) (A : Set Torus) (l : ℕ) := if l < 135 then price p A l else 0

theorem degree_bound (hA : MeasurableSet A) (hd : 1234/10000 < density A)
    (hg : HasGap p A) (l : ℕ) : chargeAt p A l ≤ allowanceAt p A l := by
  have hp : 0 < density A := by linarith
  have hr := occupied_residual hA hp p l
  have ht (M : Rows) : trace 19 M (vac p A l) =
      trace 19 M (full p A l) - trace 18 M (occ p A l) := by
    unfold vac
    rw [trace_sub,occ_block hA hp hg]
  rw [chargeAt,allowanceAt]
  split
  · rename_i h
    have hh := vacancy_bound hA hd hg l h
    rw [ht] at hh
    rw [price]
    by_cases hz : l = 0
    · subst l
      rw [ite_eq_left rfl] at hh hr ⊢
      linarith only [hh,hr,covariance_bound hA hp p]
    · rw [ite_eq_right hz] at hh hr ⊢
      linarith only [hh,hr]
  · rename_i h
    have hv := trace_nonneg (vac_model hA hp p l) (parity_ok l).1 (parity_ok l).2
    rw [ht] at hv
    have hn : l ≠ 0 := by omega
    rw [degreeMatrix,ite_eq_right h,ite_eq_right hn] at hr
    rw [ite_eq_right hn]
    linarith only [hr,hv]

theorem charge_series (p : ℝ) (A : Set Torus) : HasSum (chargeAt p A) (shellCost p A) := by
  have hh : HasSum (chargeAt p A) (∑ l ∈ Finset.range 135, chargeAt p A l) :=
    hasSum_sum_of_ne_finset_zero fun l hl => by
      rw [chargeAt,ite_eq_right (mt Finset.mem_range.mpr hl)]
  rw [total_price,← Finset.sum_congr (s₁ := Finset.range 135) (f := chargeAt p A) rfl
    (fun l hl => show chargeAt p A l = price p A l from ite_eq_left (Finset.mem_range.mp hl))]
  exact hh

theorem allowance_series (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    HasSum (allowanceAt p A) (value (evalF p A) baseline + value (T p A) links) := by
  have hh := (((parity_series hA hd p).add (diag_series hA hd p)).add
    (link_series hA hd p)).add (hasSum_ite_eq (0:ℕ) (covarCost p A + backgroundCost p A))
  rw [baseline_value hA hd]
  convert! hh using 1
  ring

theorem shell_bound (hA : MeasurableSet A) (hd : 1234/10000 < density A)
    (hg : HasGap p A) :
    shellCost p A ≤ value (evalF p A) baseline + value (T p A) links :=
  hasSum_le (degree_bound hA hd hg) (charge_series p A) (allowance_series hA (by linarith) p)

theorem spectral_bound (hA : MeasurableSet A) (hd : 1234/10000 < density A)
    (hg : HasGap p A) : spectralCost p A ≤ 124100000000 := by
  have hs := shell_bound hA hd hg
  have hh := paid_scalar hA (by linarith) hg
  linarith only [hs,hh]

end Track175.ScalarBook

namespace Track175.Record

theorem cost : CostBound (10^12) (1241 / 10000) (1234 / 10000) witness := by
  rw [cost_iff]
  intro p _ A hc hg hd
  exact ScalarBook.spectral_bound hc.measurableSet hd hg

end Track175.Record
