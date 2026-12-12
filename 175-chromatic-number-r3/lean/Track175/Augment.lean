module

public import Track175.OccupiedTrace
public import Track175.SlopeLimits

@[expose] public section

noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Rotation MeasureTheory Real Filter Bessel Topology
set_option maxHeartbeats 650000

variable {A : Set Torus} {p : ℝ}

def extend (A : Set Torus) (p : ℝ) (l : ℕ) (u : ℝ) : Family := fun i =>
  if i = 20 then 1 else if i = 19 then diffField A p l u else shells A p l i

def ambient (p : ℝ) (A : Set Torus) (l : ℕ) (u : ℝ) :=
  FGram A (vacancy A p) (extend A p l u)

theorem extend_small (A : Set Torus) (p : ℝ) (l : ℕ) (u : ℝ) {i : ℕ} (hi : i < 19) :
    extend A p l u i = shells A p l i := by
  rw [extend,ite_eq_right (by omega : i ≠ 20),ite_eq_right (by omega : i ≠ 19)]

theorem extend_19 (A : Set Torus) (p : ℝ) (l : ℕ) (u : ℝ) :
    extend A p l u 19 = diffField A p l u := by simp [extend]

theorem extend_20 (A : Set Torus) (p : ℝ) (l : ℕ) (u : ℝ) :
    extend A p l u 20 = 1 := by simp [extend]

theorem extend_field (hA : MeasurableSet A) (p : ℝ) (l : ℕ) (u : ℝ) (i : ℕ) :
    Field (extend A p l u i) := by
  unfold extend
  split
  · exact Field.const _
  split
  · exact diff_field hA p l u
  · exact proj_field hA _ _ _

theorem leading_vac (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) (u : ℝ)
    (M : Rows) : trace 19 M (ambient p A l u) = trace 19 M (vac p A l) := by
  apply trace_congr
  intro i j hi hj
  rw [ambient,FGram,extend_small _ _ _ _ hi,extend_small _ _ _ _ hj,(vac_model hA hd p l).exp]

theorem mean_proj_zero (hA : MeasurableSet A) (hd : 0 < density A) (p r : ℝ) :
    E A (proj A p r 0) = 1 := by
  have hh : Field (1 : Sample → ℝ) := Field.const _
  have he := proj_avg hA p r 0 hh
  simp only [one_mul,single hA hd,zonal,Legendre.P,Nat.cast_zero,mul_zero,zero_add,mul_one] at he
  simpa using he

theorem vac_cross (hA : MeasurableSet A) (hd : 0 < density A) (p u : ℝ) {i : ℕ} (hi : i < 19) :
    ambient p A 0 u i 20 = 1 - F p A (radiusAt i) := by
  have he : Field (shells A p 0 i) := proj_field hA _ _ _
  have h1 : Field (X A p 0 * shells A p 0 i) := (good hA _ _).field.mul he
  rw [ambient,FGram,extend_20,mul_one,extend_small _ _ _ _ hi,vacancy,sub_mul,one_mul,
    E_sub A he h1,occ_mean hA hd,shells,mean_proj_zero hA hd]

theorem vac_last (hA : MeasurableSet A) (hd : 0 < density A) (p u : ℝ) :
    ambient p A 0 u 20 20 = 1/density A - 1 := by
  rw [ambient,FGram,extend_20]
  exact vacant_mass hA hd p

theorem vac_deriv (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A) :
    ∀ᶠ u in 𝓝[≠] (1:ℝ), ambient p A 0 u 19 20 = 0 := by
  filter_upwards [diff_empty hg 0] with u hu
  rw [ambient,FGram,extend_20,extend_19,mul_one,vacancy,sub_mul,one_mul,hu,sub_zero]
  have hh : Field (1 : Sample → ℝ) := Field.const _
  simpa only [one_mul,mean_proj_zero hA hd,sub_self,zero_div] using full_diff hA p 0 u hh

def derivativeCost (p : ℝ) (A : Set Torus) (l : ℕ) :=
  (∑ i ∈ Finset.range 19, 2*(rowAt (degreeMatrix l) i 19:ℝ)*
    Moment A p l (radialJ l (R i)) (slope l)) +
    (rowAt (degreeMatrix l) 19 19:ℝ)*Moment A p l (slope l) (slope l)

theorem derivative_trace (hA : MeasurableSet A) (hd : 0 < density A)
    (hg : HasGap p A) (l : ℕ) :
    Tendsto (fun u => trace 20 (degreeMatrix l) (ambient p A l u)) (𝓝[≠] 1)
      (𝓝 (trace 19 (degreeMatrix l) (vac p A l) + derivativeCost p A l)) := by
  let V := degreeMatrix l
  have h1 (i : ℕ) (hi : i ∈ Finset.range 19) :
      Tendsto (fun u => 2*(rowAt V i 19:ℝ)*ambient p A l u i 19) (𝓝[≠] 1)
        (𝓝 (2*(rowAt V i 19:ℝ)*Moment A p l (radialJ l (R i)) (slope l))) := by
    apply Tendsto.const_mul
    refine (mixed_limit hA hd p l (R i)).congr' ?_
    filter_upwards [vacant_off hg l (fun _ => shells A p l i)] with u hu
    rw [ambient,FGram,extend_19,extend_small _ _ _ _ (Finset.mem_range.mp hi),hu]
    rfl
  have h2 : Tendsto (fun u => (rowAt V 19 19:ℝ)*ambient p A l u 19 19) (𝓝[≠] 1)
      (𝓝 ((rowAt V 19 19:ℝ)*Moment A p l (slope l) (slope l))) := by
    apply Tendsto.const_mul
    refine (square_limit hA hd p l).congr' ?_
    filter_upwards [vacant_off hg l (diffField A p l)] with u hu
    rw [ambient,FGram,extend_19,hu]
  refine ((tendsto_finsetSum _ h1).add h2).const_add _ |>.congr' ?_
  filter_upwards with u
  rw [trace_border 19 _ (show Sym (ambient p A l u) from gram_sym _ _ _),
    leading_vac hA hd,add_assoc]

end Track175.ScalarBook
