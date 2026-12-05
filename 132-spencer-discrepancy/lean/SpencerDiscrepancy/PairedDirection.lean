import SpencerDiscrepancy.Caps

/-! The two spectral costs used in the ordinary and ceiling-clock descents. -/

namespace SpencerDiscrepancy

open Module Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Fintype I]

theorem paired_direction (W : Submodule ℝ E) (v : I → E)
    (wPos wNeg bPos bNeg zPos zNeg : I → ℝ) (B V Z : ℝ) (k l : ℕ)
    (hl : 0 < l) (hdim : l ≤ finrank ℝ W) (hn : l < Fintype.card I)
    (hwP : ∀ i, 0 < wPos i) (hwM : ∀ i, 0 < wNeg i)
    (hs : 0 < ∑ i, (bPos i+bNeg i)) (hv : ∀ i, ‖v i‖^2 ≤ k)
    (hV : 0 < V) (hBV : B < V) (hZ : 1 < Z)
    (hz : ∑ i, (zPos i+zNeg i) ≤ (l:ℝ))
    (hpos : ∀ i ρ, 0 < ρ → min (wPos i) ρ ≤
      (1-mix B V Z ρ)*bPos i + mix B V Z ρ*ρ*zPos i)
    (hneg : ∀ i ρ, 0 < ρ → min (wNeg i) ρ ≤
      (1-mix B V Z ρ)*bNeg i + mix B V Z ρ*ρ*zNeg i)
    (target : ℝ)
    (hbudget : min ((k:ℝ)/l*(∑ i, (bPos i+bNeg i))) (k*V) ≤ target) :
    ∃ u : W, ‖u‖=1 ∧ ∑ i, (wPos i+wNeg i)*⟪v i,(u:E)⟫^2 ≤ target := by
  let S := ∑ i, (bPos i+bNeg i)
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hw i : 0 < wPos i+wNeg i := add_pos (hwP i) (hwM i)
  have pick (ρ : ℝ) (hr : 0 < ρ)
      (hb : (1-mix B V Z ρ)*S ≤ (1-mix B V Z ρ)*((l:ℝ)*ρ)) :
      ∃ u : W, ‖u‖=1 ∧ ∑ i, (wPos i+wNeg i)*⟪v i,(u:E)⟫^2 ≤ k*ρ := by
    have hc := paired_cap wPos wNeg bPos bNeg zPos zNeg hr.le (mix_mem hZ hr).1
      (fun i ↦ (hwP i).le) (fun i ↦ (hwM i).le) (fun i ↦ hpos i ρ hr) (fun i ↦ hneg i ρ hr) hb hz
    obtain ⟨u,hu,_,hcost⟩ := capped_direction W v _ (fun i ↦ (hw i).le) (Nat.cast_nonneg k) hr.le hv
      ((heavy_count _ hw hr hn hc).trans_le hdim)
      (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hr.le))
    exact ⟨u,hu,hcost⟩
  have hS : (l:ℝ)*(S/l)=S := by field_simp
  rcases le_total ((k:ℝ)/l*S) (k*V) with h | h
  · obtain ⟨u,hu,hcost⟩ := pick (S/l) (div_pos hs hl') (by rw [hS])
    have hm : (k:ℝ)/l*S ≤ target := (min_eq_left h) ▸ hbudget
    exact ⟨u,hu,hcost.trans ((show (k:ℝ)*(S/l) = (k:ℝ)/l*S by ring).trans_le hm)⟩
  · have hm : (k:ℝ)*V ≤ target := (min_eq_right h) ▸ hbudget
    obtain ⟨u,hu,hcost⟩ := pick V hV (by simp [mix,hBV.not_ge])
    exact ⟨u,hu,hcost.trans hm⟩

theorem cost_le_sum {l k : ℕ} (hl : 0 < l) (hk : k=l+1) (S V : ℝ) :
    min ((k:ℝ)/l*S) (k*V) ≤ S+V := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  subst k
  push_cast
  rcases le_total S ((l:ℝ)*V) with h | h
  · apply (min_le_left _ _).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hl']
    linarith
  · apply (min_le_right _ _).trans
    linarith

end SpencerDiscrepancy
