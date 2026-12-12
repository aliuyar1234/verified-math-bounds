module

public import Track175.OccupiedTrace
public import Track175.ConstantEntry

@[expose] public section

namespace Track175.ScalarBook
open Occupation Elimination Words Gram
set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable section

theorem constant_trace (l : ℕ) (G : Form) :
    trace 18 (constantPart l) G = (2*S:ℝ) *
      (trace 18 (degreeMatrix l) G - (if l = 0 then trace 18 covariance G else 0) + diagCost G) := by
  have he (i j : ℕ) (hi : i < 18) (hj : j < 18) :
      (rowAt (constantPart l) i j:ℝ) * G i j =
      (2*S:ℝ)*((rowAt (degreeMatrix l) i j:ℝ)*G i j -
        (if l = 0 then (rowAt covariance i j:ℝ)*G i j else 0) +
        (if i = j then (gAt i:ℝ)*G i j else 0)) := by
    rw [constant_entry l hi hj]
    push_cast
    split_ifs <;> ring
  rw [trace]
  calc
    _ = ∑ i ∈ Finset.range 18, ∑ j ∈ Finset.range 18, (2*S:ℝ)*
        ((rowAt (degreeMatrix l) i j:ℝ)*G i j -
        (if l = 0 then (rowAt covariance i j:ℝ)*G i j else 0) +
        (if i = j then (gAt i:ℝ)*G i j else 0)) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        he i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ = _ := by
      have hh (i : ℕ) : (∑ j ∈ Finset.range 18, if i = j then (gAt i:ℝ)*G i j else 0) =
          if i ∈ Finset.range 18 then (gAt i:ℝ)*G i i else 0 := by rw [Finset.sum_ite_eq]
      by_cases h : l = 0 <;>
        simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          hh,trace,diagCost,h,ite_true,ite_false,sub_zero,
          Finset.sum_ite_mem,Finset.inter_self]

theorem residual_bound {A : Set Torus} {w : Sample → ℝ} {X : Family} {G : Form}
    (hm : Model A w X G) (l : ℕ) :
    0 ≤ trace 18 (degreeMatrix l) G - (if l = 0 then trace 18 covariance G else 0) +
      diagCost G + linkTotal G l := by
  have hh (cs : List Entry) :
      (cs.map (fun c => 2 * c.exact l * G c.i c.j)).sum =
        (2*S:ℝ) * (cs.map (linkCharge G l)).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
      unfold Entry.exact linkCharge
      ring
  have he := residual_trace hm l
  rw [constant_trace,hh,← mul_add] at he
  exact nonneg_of_mul_nonneg_right he (by unfold S; positivity)


variable {A : Set Torus}
theorem occupied_residual (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) (l : ℕ) :
    0 ≤ trace 18 (degreeMatrix l) (occ p A l) -
      (if l = 0 then trace 18 covariance (occ p A l) else 0) +
      diagCost (occ p A l) + linkTotal (occ p A l) l :=
  residual_bound (occ_model hA hd p l) l

end
end Track175.ScalarBook
