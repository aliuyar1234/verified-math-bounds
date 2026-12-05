import Bloch.Normalize

open Set Metric Complex

namespace Bloch

/-- An open image disk with a single holomorphic inverse branch into the unit disk. -/
def HasInverseDisk (f : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ (w : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball w R) ∧
    MapsTo g (ball w R) (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball w R, f (g z) = z

private theorem undo_affine {f S F : ℂ → ℂ} {A v : ℂ} {R C : ℝ}
    (hA : A ≠ 0) (hS : MapsTo S (ball 0 1) (ball 0 1))
    (hD : DifferentiableOn ℂ S (ball 0 1))
    (hF : ∀ z ∈ ball (0 : ℂ) 1, F z = (f (S z) - v) / A)
    (hC : C ≤ ‖A‖ * R) (hi : HasInverseDisk F R) : HasInverseDisk f C := by
  obtain ⟨w, g, hg, hm, he⟩ := hi
  let T (z : ℂ) := (z-v)/A
  have ht : MapsTo T (ball (A*w+v) C) (ball w R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    have eq : T z - w = (z - (A*w+v)) / A := by dsimp [T]; field_simp; ring
    rw [eq, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hA)]
    have hh := (mem_ball.mp hz).trans_le hC
    simpa [dist_eq_norm, mul_comm] using hh
  refine ⟨A*w+v, S ∘ g ∘ T, hD.comp (hg.comp (by dsimp [T]; fun_prop) ht) (hm.comp ht),
    hS.comp (hm.comp ht), ?_⟩
  intro z hz
  have q := he (T z) (ht hz)
  rw [hF _ (hm (ht hz))] at q
  change (f (S (g (T z))) - v) / A = (z - v) / A at q
  exact sub_left_inj.mp ((div_left_inj' hA).mp q)

/-- A bound for the Bloch-normalized class supplies an attained inverse disk at
every strictly smaller positive radius for the unrestricted locally univalent class. -/
theorem transfer_normalized {C R : ℝ} (hC : 0 < C) (hCR : C < R)
    (bound : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 →
      deriv F 0 = 1 → (∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0) →
      (∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2) * ‖deriv F z‖ ≤ 1) → HasInverseDisk F R)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : deriv f 0 = 1)
    (hn : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) : HasInverseDisk f C := by
  have hR := hC.trans hCR
  let s := C / R
  have hs : 0 < s := div_pos hC hR
  have hs1 : s < 1 := (div_lt_one₀ hR).mpr hCR
  obtain ⟨a, ha, hone, hm⟩ := exists_normalizing_point hd h0 hs hs1
  let k := 1 - ‖a‖^2
  have hk : 0 < k := by
    have H := mem_ball_zero_iff.mp ha
    dsimp [k]
    nlinarith [norm_nonneg a]
  let S (z : ℂ) := (s : ℂ) * shift a z
  have hs0 : shift a 0 = a := by simp [shift]
  have hS : MapsTo S (ball (0 : ℂ) 1) (ball 0 1) := by
    intro z hz
    have hh := mem_ball_zero_iff.mp (shift_mem ha hz)
    rw [mem_ball_zero_iff]
    change ‖(s : ℂ) * shift a z‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1.le).trans_lt hh
  let A := deriv f (s * a) * (s : ℂ) * (k : ℂ)
  have Asq : ‖A‖ = s * (k * ‖deriv f (s*a)‖) := by
    simp [A, abs_of_pos hs, abs_of_pos hk]
    ring
  have hApos : s ≤ ‖A‖ := by rw [Asq]; exact le_mul_of_one_le_right hs.le hone
  have hA : A ≠ 0 := norm_pos_iff.mp (hs.trans_le hApos)
  let F (z : ℂ) := (f (S z) - f (S 0)) / A
  let V (z : ℂ) := deriv f (S z) * ((s : ℂ) * ((k : ℂ) /
      (1 + starRingEnd ℂ a * z)^2)) / A
  have Sd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) := (shift_deriv ha hz).const_mul (s : ℂ)
  have Fd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : HasDerivAt F (V z) z :=
    (((hd.differentiableAt (isOpen_ball.mem_nhds (hS hz))).hasDerivAt.comp z
      (Sd z hz)).sub_const _).div_const _
  have fz : F 0 = 0 := by simp [F]
  have dz : deriv F 0 = 1 := by
    rw [(Fd _ (mem_ball_self zero_lt_one)).deriv]
    simp [V, S, hs0, A, ← mul_assoc, hA]
  have vne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : deriv F z ≠ 0 := by
    rw [(Fd _ hz).deriv]
    have d := den_ne ha hz
    dsimp [V]
    exact div_ne_zero (mul_ne_zero (hn _ (hS hz)) (mul_ne_zero (by exact_mod_cast hs.ne')
      (div_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ d)))) hA
  have vbound (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (1-‖z‖^2)*‖deriv F z‖ ≤ 1 := by
    rw [(Fd _ hz).deriv]
    have h := hm (shift a z) (ball_subset_closedBall (shift_mem ha hz))
    rw [shift_defect ha hz] at h
    unfold V
    rw [norm_div, ← mul_div_assoc, div_le_one₀ (norm_pos_iff.mpr hA), Asq]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_pos hk]
    dsimp only [S, k] at *
    calc
      _ = s * (((1-‖a‖^2)*(1-‖z‖^2) / ‖1 + starRingEnd ℂ a * z‖^2) *
            ‖deriv f ((s : ℂ) * shift a z)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hs.le
  apply undo_affine (S := S) (v := f (S 0)) (A := A) hA hS
    (fun z hz => (Sd z hz).differentiableAt.differentiableWithinAt) (fun _ _ => rfl)
  · calc C = s * R := (div_mul_cancel₀ _ hR.ne').symm
         _ ≤ ‖A‖ * R := mul_le_mul_of_nonneg_right hApos hR.le
  · exact bound F (fun z hz => (Fd z hz).differentiableAt.differentiableWithinAt) fz dz vne vbound

end Bloch
