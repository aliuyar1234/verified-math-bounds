module

public import HerzogSchonheim.WeightedAtoms
import Mathlib.Data.Finset.Max

/-! # Merging independent copies of any additive exponent system -/

public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical
variable {ι : Type*} {S : Finset ι} {h l : ι → ℕ}

private theorem tail_flag (a : Axis) {j : ℕ} (hj : j ≤ a.cap) :
    geometric a.r a.cap (fun i => flag (j ≤ i)) = a.r^j := by
  rw [← geometric_tail a.r a.cap j hj]
  congr 1
  funext i
  by_cases h : j ≤ i <;> simp [flag,h]

private theorem split_axis (a : Axis)
    (hs : ∀ i ∈ S, 0 < h i ∧ 0 < l i ∧ a.level (h i * l i) < a.cap) :
    geometric a.r a.cap (fun j => flag (∃ i ∈ S, a.level (h i * l i) ≤ j)) ≤
      geometric a.r a.cap (fun j => geometric a.r a.cap fun k =>
        flag (∃ i ∈ S, a.level (h i) ≤ j ∧ a.level (l i) ≤ k)) := by
  rcases S.eq_empty_or_nonempty with h0 | h0
  · simp [h0,flag,geo_const]
  obtain ⟨i,hi,hl⟩ := exists_min_image S (fun i => a.level (h i * l i)) h0
  have he (j : ℕ) : (∃ k ∈ S, a.level (h k * l k) ≤ j) ↔ a.level (h i * l i) ≤ j :=
    ⟨fun ⟨k,hk,hj⟩ => (hl k hk).trans hj,fun h => ⟨i,hi,h⟩⟩
  have hc := (hs i hi).2.2
  have ha := a.add _ _ (hs i hi).1 (hs i hi).2.1
  simp_rw [he]
  rw [tail_flag a hc.le,ha,pow_add]
  rw [ha] at hc
  calc
    _ = geometric a.r a.cap (fun j => geometric a.r a.cap fun k =>
          flag (a.level (h i) ≤ j ∧ a.level (l i) ≤ k)) := by
      simp only [flag_and,geo_scale,tail_flag a (show a.level (l i) ≤ a.cap by omega)]
      simp_rw [mul_comm (flag _),geo_scale,tail_flag a (show a.level (h i) ≤ a.cap by omega)]
      exact mul_comm _ _
    _ ≤ _ := geo_mono a.pos a.lt (fun _ => geo_mono a.pos a.lt
      fun _ => flag_mono (fun h => ⟨i,hi,h⟩))

private theorem interchange (a : Axis) (c : Box) (f : ℕ → ℕ → Point → Point → ℚ) :
    (avg c fun x => avg c fun y => geometric a.r a.cap fun j =>
        geometric a.r a.cap fun k => f j k x y) =
      (geometric a.r a.cap fun j => avg c fun x => geometric a.r a.cap fun k =>
        avg c fun y => f j k x y) := by
  have he (x : Point) :
      (avg c fun y => geometric a.r a.cap fun j => geometric a.r a.cap fun k => f j k x y) =
      (geometric a.r a.cap fun j => geometric a.r a.cap fun k => avg c fun y => f j k x y) := by
    rw [avg_geo c a.r a.cap (fun y j => geometric a.r a.cap fun k => f j k x y)]
    congr 1
    exact funext fun j => avg_geo c a.r a.cap (fun y k => f j k x y)
  simp_rw [he]
  exact avg_geo c a.r a.cap (fun x j => geometric a.r a.cap fun k => avg c fun y => f j k x y)

theorem split_product (c : Box)
    (hs : ∀ i ∈ S, 0 < h i ∧ 0 < l i ∧ Fits c (h i * l i)) :
    density c S (fun i => h i * l i) ≤
      avg c fun x => avg c fun y => flag (∃ i ∈ S, Pass c (h i) x ∧ Pass c (l i) y) := by
  induction c generalizing S with
  | nil => simp [density,avg,Pass]
  | cons a c ih =>
    let T (j : ℕ) := S.filter fun i => a.level (h i * l i) ≤ j
    let V (x y : Point) := S.filter fun i => Pass c (h i) x ∧ Pass c (l i) y
    have hh (j : ℕ) : density c (T j) (fun i => h i * l i) ≤
        avg c fun x => avg c fun y => flag (∃ i ∈ V x y, a.level (h i * l i) ≤ j) := by
      refine (ih (S := T j) ?_).trans_eq ?_
      · intro i hi
        have hu := hs i (mem_filter.mp hi).1
        exact ⟨hu.1,hu.2.1,fun b hb => hu.2.2 b (List.mem_cons_of_mem _ hb)⟩
      congr 1
      funext x
      congr 1
      funext y
      simp only [T,V,mem_filter,and_assoc,and_left_comm,and_comm]
    have hfirst : density (a::c) S (fun i => h i * l i) =
        geometric a.r a.cap fun j => density c (T j) (fun i => h i * l i) := by
      simp only [density,avg,Pass,T,mem_filter,and_assoc]
    rw [hfirst]
    refine (geo_mono a.pos a.lt hh).trans ?_
    let F (j : ℕ) (x y : Point) := flag (∃ i ∈ V x y, a.level (h i * l i) ≤ j)
    rw [← avg_geo c a.r a.cap (fun x j => avg c fun y => F j x y)]
    have hi (x : Point) : (geometric a.r a.cap fun j => avg c fun y => F j x y) =
        (avg c fun y => geometric a.r a.cap fun j => F j x y) :=
      (avg_geo c a.r a.cap (fun y j => F j x y)).symm
    simp_rw [hi]
    let B (j k : ℕ) (x y : Point) := flag
      (∃ i ∈ V x y, a.level (h i) ≤ j ∧ a.level (l i) ≤ k)
    refine le_trans (b := avg c fun x => avg c fun y => geometric a.r a.cap fun j =>
      geometric a.r a.cap fun k => B j k x y) ?_ ?_
    · apply avg_mono
      intro x
      apply avg_mono
      intro y
      exact split_axis a (S := V x y) (h := h) (l := l) (fun i hi => by
        have hu := hs i (mem_filter.mp hi).1
        exact ⟨hu.1,hu.2.1,hu.2.2 a List.mem_cons_self⟩)
    rw [interchange a c B]
    simp only [avg,B,V,Pass,mem_filter,and_assoc,and_left_comm,and_comm,le_refl]

end HerzogSchonheim.Exponents
