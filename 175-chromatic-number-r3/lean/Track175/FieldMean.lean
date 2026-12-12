module

public import Track175.ProjectionField

@[expose] public section

noncomputable section
namespace Track175.Occupation
open MeasureTheory Real
set_option maxHeartbeats 450000
variable {A : Set Torus} {f g : Sample → ℝ}

theorem Field.sum {ι : Type} {v : ι → Sample → ℝ} (s : Finset ι)
    (h : ∀ i, Field (v i)) : Field (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Field.const _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem E_add (A : Set Torus) (hf : Field f) (hg : Field g) :
    E A (f+g) = E A f + E A g := by
  rw [E,E,E,integral_add' (hf.integrable _) (hg.integrable _),add_div]

theorem E_sub (A : Set Torus) (hf : Field f) (hg : Field g) :
    E A (f-g) = E A f - E A g := by
  rw [E,E,E,integral_sub' (hf.integrable _) (hg.integrable _),sub_div]

theorem E_scale (A : Set Torus) (c : ℝ) (f : Sample → ℝ) :
    E A (fun s => c * f s) = c * E A f := by
  rw [E,E,integral_const_mul,mul_div_assoc]

theorem E_sum {ι : Type} (A : Set Torus) (s : Finset ι) {v : ι → Sample → ℝ}
    (h : ∀ i, Field (v i)) :
    E A (∑ i ∈ s, v i) = ∑ i ∈ s, E A (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,E_add A (h _) (Field.sum _ h),ih]

theorem E_square (A : Set Torus) (f : Sample → ℝ) : 0 ≤ E A (f*f) :=
  E_nonneg fun s => mul_self_nonneg (f s)

theorem E_bessel (A : Set Torus) (hf : Field f) (hg : Field g) (hu : E A (g*g) ≤ 1) :
    (E A (g*f))^2 ≤ E A (f*f) := by
  let c := E A (g*f)
  have he := E_square A (f - fun s => c * g s)
  have hid : (f - fun s => c * g s) * (f - fun s => c * g s) =
      (f*f - (fun s => (2*c)*(g*f) s)) + (fun s => c^2*(g*g) s) := by
    funext s
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    ring
  have h1 : Field (f*f) := hf.mul hf
  have h2 : Field (fun s => (2*c)*(g*f) s) := (Field.const _).mul (hg.mul hf)
  have h3 : Field (fun s => c^2*(g*g) s) := (Field.const _).mul (hg.mul hg)
  have h4 : Field (f*f - (fun s => (2*c)*(g*f) s)) := h1.sub h2
  rw [hid, E_add A h4 h3,E_sub A h1 h2,E_scale A (2*c) (g*f),E_scale A (c^2) (g*g)] at he
  change c^2 ≤ _
  change 0 ≤ E A (f*f) - 2*c*c + c^2*E A (g*g) at he
  linarith only [he,mul_le_mul_of_nonneg_left hu (sq_nonneg c)]

end Track175.Occupation
