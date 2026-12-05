import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DiffBases

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of each site and the joint probabilities of distinct sites
within distance one. -/
noncomputable def shortMoments (x w : ι → ℝ) : (ι → ℝ) × (ι × ι → ℝ) :=
  (w, fun p ↦ if p.1 ≠ p.2 ∧ |x p.1-x p.2| ≤ 1 then w p.1*w p.2 else 0)

def CliqueLaw (x w : ι → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧
    ∀ a b, w a ≠ 0 → w b ≠ 0 → |x a-x b| ≤ 1

private noncomputable def merge (w : ι → ℝ) (i j k : ι) : ℝ :=
  (w k + (if k=i then w j else 0)) - (if k=j then w j else 0)

private theorem merge_mass (w : ι → ℝ) (i j : ι) :
    ∑ k, merge w i j k = ∑ k, w k := by
  simp [merge, Finset.sum_sub_distrib, Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem merge_nonneg {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (i j k : ι) :
    0 ≤ merge w i j k := by
  by_cases h : k=j
  · subst k; simp [merge]; split_ifs <;> simp_all
  · by_cases h' : k=i
    · subst k; simpa [merge,h] using add_nonneg (hw i) (hw j)
    · simpa [merge,h,h'] using hw k

private theorem merge_support {w : ι → ℝ} {i j : ι} (hij : i ≠ j) (hj : w j ≠ 0) :
    (Finset.univ.filter (fun a ↦ merge w i j a ≠ 0)).card <
      (Finset.univ.filter (fun a ↦ w a ≠ 0)).card ∨ w i = 0 := by
  by_cases hi : w i = 0
  · exact Or.inr hi
  left
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    by_cases hai : a=i
    · simpa [hai] using hi
    by_cases haj : a=j
    · simp [merge, haj, hij.symm] at ha
    · simpa [merge, hai, haj] using ha
  · exact ⟨j, by simp [hj], by simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_not]; simp [merge,hij.symm]⟩

omit [Fintype ι] in
private theorem merge_moments (w x : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (hfar : 1 < |x i-x j|) (hpos : 0 < w i + w j) :
    (w i/(w i+w j)) • shortMoments x (merge w i j) +
    (w j/(w i+w j)) • shortMoments x (merge w j i) = shortMoments x w := by
  let a := w i/(w i+w j)
  let b := w j/(w i+w j)
  have hab : a+b=1 := by dsimp [a,b]; field_simp
  have oneBody (k : ι) : a*merge w i j k + b*merge w j i k = w k := by
    by_cases h : k=i
    · subst k; simp [merge,hij,a,b]; field_simp
    by_cases h' : k=j
    · subst k; simp [merge,hij.symm,a,b]; field_simp; ring
    simp [merge,h,h']
    rw [← add_mul,hab,one_mul]
  apply Prod.ext
  · funext k
    exact oneBody k
  · funext p
    obtain ⟨k,l⟩ := p
    change a*(if _ then _ else _) + b*(if _ then _ else _) = (if _ then _ else _)
    by_cases he : k ≠ l ∧ |x k - x l| ≤ 1
    · simp [he.1,he.2]
      have hfree : (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) := by
        by_contra! h
        have hk : k=i ∨ k=j := by tauto
        have hl : l=i ∨ l=j := by tauto
        have hfar' : 1 < |x j - x i| := (abs_sub_comm (x i) (x j)) ▸ hfar
        rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> first | exact he.1 rfl | linarith [he.2]
      rcases hfree with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have hk₁ : merge w i j k = w k := by simp [merge,hi,hj]
        have hk₂ : merge w j i k = w k := by simp [merge,hi,hj]
        rw [hk₁,hk₂,← oneBody l]; ring
      · have hl₁ : merge w i j l = w l := by simp [merge,hi,hj]
        have hl₂ : merge w j i l = w l := by simp [merge,hi,hj]
        rw [hl₁,hl₂,← oneBody k]; ring
    · simp [he]

/-- Finite line pruning simultaneously preserves the expected one-site masses
and every short off-diagonal pair mass. The mixture uses only unit-diameter laws. -/
theorem finite_line_pruning (x w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) :
    shortMoments x w ∈ convexHull ℝ (shortMoments x '' {v | CliqueLaw x v}) := by
  classical
  by_cases h : ∀ i j, w i ≠ 0 → w j ≠ 0 → |x i-x j| ≤ 1
  · exact subset_convexHull ℝ _ ⟨w, ⟨hw,hm,h⟩, rfl⟩
  push Not at h
  obtain ⟨i,j,hi,hj,hfar⟩ := h
  have hij : i ≠ j := by rintro rfl; norm_num at hfar
  have hpos : 0 < w i+w j := add_pos (lt_of_le_of_ne (hw i) (Ne.symm hi))
    (lt_of_le_of_ne (hw j) (Ne.symm hj))
  have hap := finite_line_pruning x (merge w i j) (merge_nonneg hw i j) ((merge_mass w i j).trans hm)
  have hbp := finite_line_pruning x (merge w j i) (merge_nonneg hw j i) ((merge_mass w j i).trans hm)
  rw [← merge_moments w x hij hfar hpos]
  apply convex_convexHull ℝ _ hap hbp (div_nonneg (hw i) hpos.le) (div_nonneg (hw j) hpos.le)
  field_simp
termination_by (Finset.univ.filter (fun a ↦ w a ≠ 0)).card
decreasing_by
  · exact (merge_support hij hj).resolve_right hi
  · exact (merge_support hij.symm hi).resolve_right hj

end
end DiffBases
