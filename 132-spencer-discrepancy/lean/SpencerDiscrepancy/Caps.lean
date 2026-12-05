import SpencerDiscrepancy.Cells.Soundness
import SpencerDiscrepancy.Spectral

/-! The continuous threshold family, the cap after pairing signed rows, and its heavy-row count. -/

namespace SpencerDiscrepancy

open Finset
open scoped RealInnerProductSpace

noncomputable section

def mix (B V Z ρ : ℝ) : ℝ :=
  if ρ ≤ B then 0 else if V ≤ ρ then 1 else (ρ-B)/(Z*ρ-B)

theorem mix_mem {B V Z ρ : ℝ} (hZ : 1 < Z) (hρ : 0 < ρ) :
    0 ≤ mix B V Z ρ ∧ mix B V Z ρ ≤ 1 := by
  unfold mix
  split_ifs with hB hV
  · norm_num
  · norm_num
  · have hden : 0 < Z*ρ-B := by nlinarith [mul_pos (sub_pos.mpr hZ) hρ]
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by
      nlinarith [mul_pos (sub_pos.mpr hZ) hρ])⟩

theorem Cells.EndpointBounds.cap_law {B V Z z b w ρ : ℝ}
    (h : Cells.EndpointBounds B V Z z b w) (hz : 0 ≤ z) (hZ : 1 < Z) (hρ : 0 < ρ) :
    min w ρ ≤ (1-mix B V Z ρ)*b + mix B V Z ρ*ρ*z := by
  unfold mix
  split_ifs with hB hV
  · simpa using (min_le_left w ρ).trans h.charge
  · simpa using (min_le_left w ρ).trans (h.cap.trans (mul_le_mul_of_nonneg_right hV hz))
  · have hden : 0 < Z*ρ-B := by nlinarith [mul_pos (sub_pos.mpr hZ) hρ]
    apply (min_le_left w ρ).trans
    have hm := h.mixed ρ (le_of_not_ge hB) (le_of_not_ge hV)
    set D := Z*ρ-B with hD
    have hDpos : 0 < D := hden
    field_simp [hDpos]
    rw [hD]
    linarith

theorem tail_cap {B V Z z w ρ : ℝ} (hz : Z ≤ z) (hZ : 1 < Z) (hρ : 0 < ρ) :
    min w ρ ≤ (1-mix B V Z ρ)*B + mix B V Z ρ*ρ*z := by
  apply (min_le_right w ρ).trans
  unfold mix
  split_ifs with hB hV
  · simpa using hB
  · simp
    nlinarith [mul_nonneg hρ.le (show 0 ≤ z-1 by linarith)]
  · have hden : 0 < Z*ρ-B := by nlinarith [mul_pos (sub_pos.mpr hZ) hρ]
    have hnum : 0 ≤ (ρ-B)*ρ := mul_nonneg (by linarith) hρ.le
    have he : (1-(ρ-B)/(Z*ρ-B))*B + (ρ-B)/(Z*ρ-B)*ρ*Z = ρ := by
      set D := Z*ρ-B with hD
      have hDpos : 0 < D := hden
      field_simp [hDpos.ne']
      rw [hD]
      ring
    calc ρ = _ := he.symm
         _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hz
           (mul_nonneg (div_nonneg (by linarith) hden.le) hρ.le))

theorem paired_cap {I : Type*} [Fintype I] (wPos wNeg bPos bNeg zPos zNeg : I → ℝ)
    {ρ θ l : ℝ} (hρ : 0 ≤ ρ) (htheta : 0 ≤ θ)
    (hwPos : ∀ i, 0 ≤ wPos i) (hwNeg : ∀ i, 0 ≤ wNeg i)
    (hp : ∀ i, min (wPos i) ρ ≤ (1-θ)*bPos i + θ*ρ*zPos i)
    (hm : ∀ i, min (wNeg i) ρ ≤ (1-θ)*bNeg i + θ*ρ*zNeg i)
    (hb : (1-θ)*(∑ i, (bPos i + bNeg i)) ≤ (1-θ)*(l*ρ))
    (hz : ∑ i, (zPos i + zNeg i) ≤ l) :
    ∑ i, min (wPos i+wNeg i) ρ ≤ l*ρ := by
  have hc i : min (wPos i+wNeg i) ρ ≤ min (wPos i) ρ + min (wNeg i) ρ := by
    rcases le_total (wPos i) ρ with h | h <;> rcases le_total (wNeg i) ρ with h' | h'
      <;> simp only [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h']
      <;> first | exact min_le_left _ _ | exact (min_le_right _ _).trans (by linarith [hwPos i,hwNeg i])
  calc _ ≤ ∑ i, (((1-θ)*bPos i + θ*ρ*zPos i) + ((1-θ)*bNeg i + θ*ρ*zNeg i)) :=
         sum_le_sum fun i _ ↦ (hc i).trans (add_le_add (hp i) (hm i))
       _ = (1-θ)*(∑ i, (bPos i+bNeg i)) + (θ*ρ)*(∑ i, (zPos i+zNeg i)) := by
         simp [mul_sum, sum_add_distrib, mul_add]; ring
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hz (mul_nonneg htheta hρ)]

theorem heavy_count {I : Type*} [Fintype I] (w : I → ℝ) {m : ℕ} {ρ : ℝ}
    (hw : ∀ i, 0 < w i) (hρ : 0 < ρ) (hm : m < Fintype.card I)
    (hcap : ∑ i, min (w i) ρ ≤ (m : ℝ)*ρ) :
    (univ.filter fun i ↦ ρ < w i).card < m := by
  classical
  let H := univ.filter (fun i ↦ ρ < w i)
  by_contra! h
  change m ≤ H.card at h
  have hsum : ∑ i ∈ H, min (w i) ρ = (H.card : ℝ)*ρ := by
    calc _ = ∑ _ ∈ H, ρ := sum_congr rfl fun i hi ↦ min_eq_right (le_of_lt (mem_filter.mp hi).2)
         _ = _ := by simp
  have hle : (H.card : ℝ)*ρ ≤ (m : ℝ)*ρ := by
    rw [← hsum]
    exact (sum_le_univ_sum_of_nonneg fun i ↦ le_min (hw i).le hρ.le).trans hcap
  have hcm : H.card = m := le_antisymm (by exact_mod_cast (le_of_mul_le_mul_right hle hρ)) h
  have Hlt : H ⊂ univ := lt_of_le_of_ne (subset_univ _) (by
    intro he; have hh := congrArg Finset.card he; simp [hcm] at hh; omega)
  have hrest := sum_pos (f := fun i ↦ min (w i) ρ) (fun i _ ↦ lt_min (hw i) hρ)
    (sdiff_nonempty.mpr Hlt.2)
  have he := sum_sdiff (subset_univ H) (f := fun i ↦ min (w i) ρ)
  rw [hsum,hcm] at he
  linarith

end
end SpencerDiscrepancy
