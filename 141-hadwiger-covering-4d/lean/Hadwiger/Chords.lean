import Hadwiger.Illumination
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Notation

open Set
open scoped BigOperators

namespace Hadwiger

/-- An interior point with positive residual weight keeps a weighted sum interior. -/
theorem weighted_interior {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {K : Set E} (hc : Convex ℝ K) {o : E} (ho : o ∈ interior K)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i < 1)
    (p : ι → E) (hp : ∀ i, p i ∈ K) :
    (1 - ∑ i, w i) • o + ∑ i, w i • p i ∈ interior K := by
  classical
  by_cases hz : ∑ i, w i = 0
  · have hwi := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hw i)).mp hz
    simpa [hz, hwi] using ho
  · have hs' := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw i) (Ne.symm hz)
    have hbar := hc.centerMass_mem (fun i (_ : i ∈ Finset.univ) => hw i) hs' (fun i _ => hp i)
    have hm := hc.combo_interior_self_mem_interior ho hbar (sub_pos.mpr hs) hs'.le
      (sub_add_cancel 1 _)
    simpa [Finset.centerMass, smul_smul, hz] using hm

/-- A translate of each unit coordinate segment lies in the body. -/
def AxisChords {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  ∃ a : Fin n → Fin n → ℝ, ∀ i, a i ∈ K ∧ a i + Pi.single i 1 ∈ K

/-- The translation is shared by every point in the box, including its boundary. -/
theorem axis_box_translate {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (chords : AxisChords K) (l h : Fin n → ℝ)
    (hwidth : l ≤ h) (hsum : ∑ i, (h i - l i) < 1) :
    ∃ v : Fin n → ℝ, ∀ x ∈ Icc l h, x + v ∈ interior K := by
  classical
  obtain ⟨o, ho⟩ := hi
  obtain ⟨a, ha⟩ := chords
  let w (i : Fin n) := h i - l i
  refine ⟨(1 - ∑ i, w i) • o + (∑ i, w i • a i) - l, ?_⟩
  intro x hx
  let r (i : Fin n) := if w i = 0 then 0 else (x i - l i) / w i
  have wr (i) : w i * r i = x i - l i := by
    have hl := hx.1 i
    have hu := hx.2 i
    dsimp [r,w]
    split_ifs with hz
    · linarith
    · field_simp
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1 := by
    by_cases hz : w i = 0
    · simp [r,hz]
    · have hp : 0 < w i := lt_of_le_of_ne (sub_nonneg.mpr (hwidth i)) (Ne.symm hz)
      simp [r, hz]
      exact ⟨div_nonneg (sub_nonneg.mpr (hx.1 i)) hp.le,
        (div_le_one hp).mpr (sub_le_sub_right (hx.2 i) _)⟩
  let p (i : Fin n) := a i + r i • Pi.single i (1 : ℝ)
  have hp (i) : p i ∈ K := by
    have hm := hc (ha i).1 (ha i).2 (sub_nonneg.mpr (hr i).2) (hr i).1
      (sub_add_cancel 1 _)
    simpa [p, smul_add, ← add_assoc, ← add_smul] using hm
  have inside := weighted_interior hc ho w (fun i => sub_nonneg.mpr (hwidth i)) hsum p hp
  convert inside using 1
  ext j
  simp [p, smul_add, smul_smul, wr, Finset.sum_add_distrib, Finset.sum_apply,
    Pi.single_apply, smul_eq_mul]
  ring

/-- A single nonzero direction illuminates the entire translated-back box. -/
theorem axis_box_light {n : ℕ} [NeZero n] {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (chords : AxisChords K) (l h : Fin n → ℝ)
    (hwidth : l ≤ h) (hsum : ∑ i, (h i - l i) < 1) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ Icc l h ⊆ light K u := by
  obtain ⟨v,hv⟩ := axis_box_translate hc hi chords l h hwidth hsum
  by_cases hz : v = 0
  · obtain ⟨u, hu⟩ := exists_ne (0 : Fin n → ℝ)
    exact ⟨u, hu, fun x hx => interior_subset_light K u (by simpa [hz] using hv x hx)⟩
  · exact ⟨v, hz, fun x hx => ⟨1, zero_lt_one, by simpa using hv x hx⟩⟩

end Hadwiger
