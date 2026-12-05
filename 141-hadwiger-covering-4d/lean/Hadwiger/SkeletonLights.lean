import Hadwiger.QuarterBoxes
import Hadwiger.StrictBoxes
import Hadwiger.Chords
import Hadwiger.Rays

open Set
open scoped BigOperators

namespace Hadwiger

def SkeletonAt (d : ℝ) (x : Point) : Prop :=
  x ∈ Cube d ∧ ∃ i j : Fin 4, i ≠ j ∧ OnSide d (x i) ∧ OnSide d (x j)

private theorem div_skeleton {d : ℝ} (hd : 0 < d) {x : Point} (hx : SkeletonAt d x) :
    Skeleton (fun k => x k / d) := by
  obtain ⟨hb,i,j,hij,hi,hj⟩ := hx
  have side {z} (h : OnSide d z) : z/d = 0 ∨ z/d = 1 := by
    rcases h with rfl | rfl <;> simp [hd.ne']
  refine ⟨fun k => ⟨div_nonneg (hb k).1 hd.le, (div_le_one hd).mpr (hb k).2⟩,?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i,j,h,side hi,side hj⟩
  · exact ⟨j,i,h,side hj,side hi⟩

private theorem grid_lights {K : Set Point} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (chords : AxisChords K) {n : ℕ} (boxes : Fin n → GridBox) (D : ℤ) (hD : 0 < D)
    (d : ℝ) (hd : 0 < d)
    (width : ∀ i, (∀ k, (boxes i).lo k ≤ (boxes i).hi k) ∧ d/D * (boxes i).width < 1)
    (covers : ∀ x, Skeleton x → ∃ i, (boxes i).Contains D x) :
    ∃ u : Fin n → Point, (∀ i, u i ≠ 0) ∧ ∀ x, SkeletonAt d x → ∃ i, x ∈ light K (u i) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let r := d / (D : ℝ)
  have hr : 0 < r := div_pos hd hD'
  let l i (k : Fin 4) := r * (boxes i).lo k
  let h i (k : Fin 4) := r * (boxes i).hi k
  have ordered (i : Fin n) : l i ≤ h i :=
    fun k => mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((width i).1 k)) hr.le
  have sum (i : Fin n) : ∑ k, (h i k - l i k) < 1 := by
    have eq : ∑ k, (h i k - l i k) = r * (boxes i).width := by
      simp [h,l,GridBox.width,Finset.mul_sum,mul_sub]
    rw [eq]
    exact (width i).2
  choose u hu hcover using fun i => axis_box_light hc hi chords (l i) (h i) (ordered i) (sum i)
  refine ⟨u,hu,fun x hx => ?_⟩
  obtain ⟨i,hx'⟩ := covers _ (div_skeleton hd hx)
  refine ⟨i,hcover i ⟨?_,?_⟩⟩
  all_goals
    intro k
    have e : r * ((D : ℝ) * (x k / d)) = x k := by
      dsimp [r]; field_simp
    first
    | exact (mul_le_mul_of_nonneg_left (hx' k).1 hr.le).trans e.le
    | exact e.ge.trans (mul_le_mul_of_nonneg_left (hx' k).2 hr.le)

theorem strict_skeleton_lights {K : Set Point} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (chords : AxisChords K) :
    ∃ u : Fin 89 → Point, (∀ i, u i ≠ 0) ∧ ∀ x, SkeletonAt 1 x → ∃ i, x ∈ light K (u i) := by
  apply grid_lights hc hi chords StrictBoxes.boxes StrictBoxes.denominator (by decide)
    1 zero_lt_one _ (fun _ hx => StrictBoxes.covers hx)
  intro i
  obtain ⟨h,h'⟩ := StrictBoxes.widths i
  refine ⟨h,?_⟩
  rw [one_div, ← div_eq_inv_mul, div_lt_one (by exact_mod_cast (show 0 < StrictBoxes.denominator by decide))]
  exact_mod_cast h'

theorem retreated_skeleton_lights {K : Set Point} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (chords : AxisChords K) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ u : Fin 88 → Point, (∀ i, u i ≠ 0) ∧ ∀ x, SkeletonAt d x → ∃ i, x ∈ light K (u i) := by
  apply grid_lights hc hi chords QuarterBoxes.boxes QuarterBoxes.denominator (by decide)
    d hd _ (fun _ hx => QuarterBoxes.covers hx)
  intro i
  obtain ⟨h,h'⟩ := QuarterBoxes.widths i
  exact ⟨h,by simpa [h',QuarterBoxes.denominator] using hd'⟩

end Hadwiger
