module

public import Track175.Background

@[expose] public section

noncomputable section
namespace Track175.ScalarBook
open Occupation Elimination Words Gram Rotation MeasureTheory Real Filter Bessel Topology Triangle
set_option maxHeartbeats 850000

variable {A : Set Torus} {p : ℝ}

theorem finite_series {α : Type} (s : Finset α) {v : ℕ → α → ℝ} {a : α → ℝ}
    (h : ∀ i ∈ s, HasSum (fun l => v l i) (a i)) :
    HasSum (fun l => ∑ i ∈ s, v l i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem radial_abs (p : ℝ) (A : Set Torus) (r : ℝ) : radial p A |r| = radial p A r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · simp only [abs_of_nonpos h,radial,mul_neg,sinc_neg]

theorem radius_diff (p : ℝ) (A : Set Torus) (i j : ℕ) :
    F p A (radiusAt i-radiusAt j+(radiusAt j-radiusAt i)) = radial p A (R i-R j) := by
  rw [← radial_abs,F,R,R]
  congr 1
  rcases le_total (radiusAt i) (radiusAt j) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)))]
    ring

theorem radius_sum (p : ℝ) (A : Set Torus) (i j : ℕ) :
    F p A (radiusAt i+radiusAt j) = radial p A (R i+R j) := by
  rw [F,R,R,Nat.cast_add,add_div]

theorem half_eq {a : ℤ} (ha : a % 2 = 0) : ((a/2:ℤ):ℝ) = (a:ℝ)/2 := by
  rw [eq_div_iff (by norm_num)]
  exact_mod_cast (show a/2 * 2 = a by omega)

theorem parity_entry (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ)
    {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    HasSum (fun l => (rowAt (parityMatrix l) i j:ℝ)*full p A l i j)
      (value (evalF p A) (parityRow i j)) := by
  have he := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp parity_integral i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  have hs : (rowAt evenTail i j + rowAt oddTail i j)%2 = 0 := by omega
  have ht : (rowAt evenTail i j - rowAt oddTail i j)%2 = 0 := by omega
  simp only [parityRow,D,value,evalF,add_zero,half_eq hs,half_eq ht,Int.cast_add,Int.cast_sub,
    radius_diff,radius_sum]
  refine (full_parity hA hd p (R i) (R j) (rowAt evenTail i j) (rowAt oddTail i j)).congr_fun ?_
  intro l
  unfold parityMatrix full
  split <;> rfl

theorem sum_flat {α : Type} (f : Key → ℝ) (g : α → List Item) (l : List α) :
    value f (l.flatMap g) = (l.map (fun x => value f (g x))).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih => rw [List.flatMap_cons,value_append,ih,List.map_cons,List.sum_cons]

def parityItems := (List.range 19).flatMap (fun i => (List.range 19).flatMap (parityRow i))

theorem parity_series (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    HasSum (fun l => trace 19 (parityMatrix l) (full p A l)) (value (evalF p A) parityItems) := by
  rw [parityItems,sum_flat,← range_list]
  unfold trace
  apply finite_series
  intro i hi
  rw [sum_flat,← range_list]
  apply finite_series
  intro j hj
  exact parity_entry hA hd p (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

def diagValue (p : ℝ) (A : Set Torus) :=
  ∑ i ∈ Finset.range 18, (gAt i:ℝ) * F p A (radiusAt i)

theorem diag_series (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    HasSum (fun l => diagCost (occ p A l)) (diagValue p A) := by
  unfold diagCost diagValue
  apply finite_series
  intro i _
  exact (occupied_diagonal hA hd p (R_nn i)).mul_left _

theorem covar_list (p : ℝ) (A : Set Torus) (l : List ℕ) :
    value (evalF p A) (l.map covar) =
      (l.map (fun i => (2*(rowAt covariance i 18:ℝ) + (gAt i:ℝ) -
        2*(rowAt background i 20:ℝ)) * F p A (radiusAt i))).sum := by
  induction l with
  | nil => simp [value]
  | cons i l ih =>
    rw [List.map_cons,value,ih,List.map_cons,List.sum_cons]
    simp only [covar,gAt,D,evalF,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]

theorem baseline_value (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    value (evalF p A) baseline = covarCost p A + backgroundCost p A + diagValue p A +
      value (evalF p A) parityItems := by
  change value (evalF p A) (D 0 (rowAt covariance 18 18 - 808473530) ::
    ((List.range 18).map covar ++ parityItems)) = _
  rw [value,value_append,covar_list,← range_list]
  simp only [D,evalF,at_zero hA hd,Int.cast_sub,Int.cast_ofNat,mul_one,
    add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,covarCost,backgroundCost,diagValue]
  ring

end Track175.ScalarBook
