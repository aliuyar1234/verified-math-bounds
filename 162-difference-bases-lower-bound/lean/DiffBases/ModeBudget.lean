import DiffBases.TrigEnclosures

open Real

namespace DiffBases.KernelGrid

structure ModeBudget where
  frequency : ℚ
  turns : ℕ
  upper : ℚ

def ModeBudget.check (m : ℚ) (v : ModeBudget) : Bool :=
  decide (0 < v.frequency ∧ 0 < v.upper ∧
    1-2*m+2*m*Trig.sineUpper 39 v.turns v.frequency/v.frequency ≤ v.upper^2)

def lookup (rows : List ModeBudget) (w : ℚ) : ℚ :=
  (rows.find? (fun v ↦ v.frequency == w)).map (·.upper) |>.getD 0

def present (rows : List ModeBudget) (w : ℚ) := rows.any (fun v ↦ v.frequency == w)

theorem lookup_sound (rows : List ModeBudget) (w m : ℚ) (hm : 0 ≤ m)
    (checks : rows.all (fun v ↦ v.check m) = true) (hw : present rows w = true) :
    0 < (w:ℝ) ∧ 0 < (lookup rows w:ℝ) ∧
      1-2*(m:ℝ)+2*m*(sin w/w) ≤ (lookup rows w:ℝ)^2 := by
  induction rows with
  | nil => simp [present] at hw
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at checks
    by_cases h : v.frequency=w
    · simp only [lookup,List.find?_cons,h,beq_self_eq_true,Option.map_some,Option.getD_some]
      have hv := checks.1
      simp only [ModeBudget.check,decide_eq_true_eq] at hv
      have hw' : 0 < (w:ℝ) := by rw [← h]; exact_mod_cast hv.1
      refine ⟨hw',by exact_mod_cast hv.2.1,?_⟩
      have hh := hv.2.2
      rw [h] at hh
      have hr : 1-2*(m:ℝ)+2*m*(Trig.sineUpper 39 v.turns w:ℝ)/w ≤ (v.upper:ℝ)^2 := by exact_mod_cast hh
      have H := div_le_div_of_nonneg_right (Trig.sineUpper_sound 39 v.turns w) hw'.le
      have hm' : 0 ≤ (m:ℝ) := by exact_mod_cast hm
      have hc := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 2*(m:ℝ))
      simpa only [mul_div_assoc] using (add_le_add (le_refl (1-2*(m:ℝ))) hc).trans (by simpa only [mul_div_assoc] using hr)
    · have h' : (v.frequency==w) = false := by simpa using h
      simpa [lookup,h'] using ih checks.2 (by simpa [present,h'] using hw)

end DiffBases.KernelGrid
