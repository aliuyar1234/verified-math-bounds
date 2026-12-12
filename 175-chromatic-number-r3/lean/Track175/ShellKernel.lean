module

public import Track175.Occupation

@[expose] public section

/-! Positive definite kernels before decomposition into angular degrees.
A vacant or occupied center gives a separate Gram form. The extra symbol
none denotes the constant field on both sides. -/
noncomputable section
namespace Track175.Occupation
open Rotation MeasureTheory Real
open scoped Classical
set_option maxHeartbeats 1500000

variable {A : Set Torus} {p : ℝ}

def Positive {α : Type} (K : α → α → ℝ) : Prop :=
  ∀ (n : ℕ) (u : Fin n → α) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * K (u i) (u j)

def gram {α : Type} (A : Set Torus) (g : Sample → ℝ) (Y : α → Sample → ℝ) (u v : α) : ℝ :=
  E A (g * (Y u * Y v))

theorem gram_positive {α : Type} (A : Set Torus) {g : Sample → ℝ}
    (hg : Good g) {Y : α → Sample → ℝ} (hy : ∀ u, Good (Y u)) :
    Positive (gram A g Y) := by
  intro n u a
  let f := fun (i j : Fin n) (s : Sample) =>
    (a i*a j) * (g s*(Y (u i) s * Y (u j) s))
  have hi (i j : Fin n) : Integrable (f i j) μ :=
    (hg.mul ((hy _).mul (hy _))).integrable.const_mul _
  have hn (s : Sample) : 0 ≤ ∑ i, ∑ j, f i j s := by
    have he : (∑ i, ∑ j, f i j s) = g s * (∑ i, a i*Y (u i) s)^2 := by
      rw [sq, Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold f; ring
    rw [he]; exact mul_nonneg (hg.2 _).1 (sq_nonneg _)
  have he : 0 ≤ (∫ s, ∑ i, ∑ j, f i j s ∂μ) / density A :=
    div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.sum_div] at he
  refine he.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold f gram E
  rw [integral_const_mul, mul_div_assoc]
  rfl

def vacancy (A : Set Torus) (p : ℝ) : Sample → ℝ := 1 - X A p 0

def extended (A : Set Torus) (p : ℝ) : Option Space → Sample → ℝ
  | none => 1
  | some u => X A p u

def occupied (p : ℝ) (A : Set Torus) := gram A (X A p 0) (extended A p)
def vacant (p : ℝ) (A : Set Torus) := gram A (vacancy A p) (extended A p)

theorem vacancy_good (hA : MeasurableSet A) (p : ℝ) : Good (vacancy A p) := by
  constructor
  · exact measurable_const.sub (measurable_X hA p _)
  · intro s
    exact ⟨sub_nonneg.mpr (bounds A p 0 s).2, sub_le_self _ (bounds A p 0 s).1⟩

theorem extended_good (hA : MeasurableSet A) (p : ℝ) (u : Option Space) :
    Good (extended A p u) := by
  cases u with
  | none => exact ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  | some v => exact good hA p v

theorem occupied_positive (hA : MeasurableSet A) (p : ℝ) : Positive (occupied p A) :=
  gram_positive A (good hA p _) (extended_good hA p)

theorem vacant_positive (hA : MeasurableSet A) (p : ℝ) : Positive (vacant p A) :=
  gram_positive A (vacancy_good hA p) (extended_good hA p)

theorem occupied_pair (p : ℝ) (A : Set Torus) (u v : Space) :
    occupied p A (some u) (some v) = triple p A u v := rfl

theorem occupied_mass (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    occupied p A none none = 1 := by
  simp only [occupied,gram,extended,mul_one]
  exact single hA hd p 0

theorem occupied_mean (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    occupied p A (some u) none = radial p A ‖u‖ := by
  simpa only [occupied,gram,extended,mul_one,sub_zero] using pair hA hd p 0 u

theorem occupied_diag (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    triple p A u u = radial p A ‖u‖ := by
  have he : X A p u * X A p u = X A p u := by funext s; simp [X]
  rw [triple,joint,he,pair hA hd,sub_zero]

theorem decomposition (hA : MeasurableSet A) (p : ℝ) (u v : Option Space) :
    vacant p A u v = E A (extended A p u * extended A p v) - occupied p A u v := by
  have hg := (extended_good hA p u).mul (extended_good hA p v)
  unfold occupied vacant vacancy gram E
  rw [sub_mul, one_mul, integral_sub' hg.integrable ((good hA p 0).mul hg).integrable, sub_div]

theorem vacant_pair (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u v : Space) :
    vacant p A (some u) (some v) = radial p A ‖u-v‖ - triple p A u v := by
  rw [decomposition hA,extended,extended,pair hA hd,norm_sub_rev,occupied_pair]

theorem vacant_mean (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (u : Space) :
    vacant p A (some u) none = 1 - radial p A ‖u‖ := by
  rw [decomposition hA,extended,extended,mul_one,single hA hd,occupied_mean hA hd]

theorem vacant_mass (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    vacant p A none none = 1/density A - 1 := by
  rw [decomposition hA,extended,mul_one,occupied_mass hA hd]
  simp [E]

theorem empty_shell (hg : HasGap p A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Space, |‖u‖-1| < ε → ∀ v, occupied p A (some u) v = 0 := by
  obtain ⟨ε,hε,he⟩ := hg
  refine ⟨ε,hε,?_⟩
  intro u hu v
  have hh : X A p 0 * X A p u = 0 := by
    funext s
    simp only [Pi.mul_apply,X,map_zero,wrap_zero,add_zero,Pi.zero_apply]
    by_cases h : s.2 ∈ A
    · have h' := he s.2 h (action s.1 u) (by rwa [LinearIsometryEquiv.norm_map])
      simp [h']
    · simp [h]
  rw [occupied,gram,extended, ← mul_assoc, hh,zero_mul]
  simp [E]

end Track175.Occupation
