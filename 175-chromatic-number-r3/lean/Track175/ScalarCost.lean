module

public import Track175.ScalarBook

@[expose] public section

namespace Track175.ScalarBook
open Record Record.Data Triangle Words Gram Occupation
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def shellChunks := (chunks.headD []).drop 2 :: chunks.tail

noncomputable section

def shellCost (p : ℝ) (A : Set Torus) := addUp (addUp (addUp (momentOf p A))) shellChunks

theorem add_append (f : Term → ℝ) (a b : List Term) :
    addUp f (a ++ b) = addUp f a + addUp f b := by
  induction a with
  | nil => simp [addUp]
  | cons q qs ih => rw [List.cons_append,addUp,ih,addUp,add_assoc]

theorem split_chunks (f : Term → ℝ) :
    addUp (addUp (addUp f)) chunks =
      addUp f scalarSheet + addUp (addUp (addUp f)) shellChunks := by
  rw [scalarSheet, add_append]
  change ((addUp f b000Terms + (addUp f b001Terms +
    addUp (addUp f) ((chunks.headD []).drop 2))) +
    addUp (addUp (addUp f)) chunks.tail) =
    (addUp f b000Terms + addUp f b001Terms) +
      (addUp (addUp f) ((chunks.headD []).drop 2) + addUp (addUp (addUp f)) chunks.tail)
  simp only [add_assoc]

variable {A : Set Torus} {p : ℝ}

theorem line_value (hA : MeasurableSet A) (hd : 0 < density A)
    (p : ℝ) (d : ℕ) (c : ℤ) (hc : 0 ≤ c) (hd' : 0 < d) (hu : d < 2000) :
    0 ≤ value (evalF p A) (linear d c) := by
  have ht : 0 < (d:ℝ) := by exact_mod_cast hd'
  have hu' : (d:ℝ) < 2000 := by exact_mod_cast hu
  have he := line_nonneg hA hd p (r := d/1000) (by positivity) (by linarith)
  have hc' : (0:ℝ) ≤ c := by exact_mod_cast hc
  simp only [linear, D, value, evalF, at_zero hA hd]
  unfold F
  push_cast
  rw [show 2*(d:ℝ)/1000 = 2*(d/1000) by ring]
  linarith only [mul_nonneg hc' he]

theorem lines_pos (hA : MeasurableSet A) (hd : 0 < density A) (p : ℝ) :
    0 ≤ value (evalF p A) lines := by
  simp only [lines, value_append]
  refine add_nonneg ?_ (line_value hA hd p _ _ (by decide) (by decide) (by decide))
  refine add_nonneg ?_ (line_value hA hd p _ _ (by decide) (by decide) (by decide))
  refine add_nonneg ?_ (line_value hA hd p _ _ (by decide) (by decide) (by decide))
  refine add_nonneg ?_ (line_value hA hd p _ _ (by decide) (by decide) (by decide))
  refine add_nonneg ?_ (line_value hA hd p _ _ (by decide) (by decide) (by decide))
  simp only [value,D,evalF,add_zero]
  exact mul_nonneg (by norm_num) (F_nonneg hA hd p 920)

theorem scalar_identity (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A) :
    spectralCost p A + value (evalF p A) baseline + value (evalF p A) lines +
        ((uppers.map (upperScalar (F p A))).sum + (cuts.map (cutScalar (F p A))).sum) =
      124100000000 + shellCost p A := by
  have he := exact_equation hA hd p
  rw [equation,value_append,value_append,value_append,value_append,value_append,
    getScalar_value p A scalar_shape,upper_value,cut_value hA hd] at he
  simp only [value,D,evalF,at_zero hA hd,at_unit hA hd hg,Int.cast_sub,Int.cast_neg,
    Int.cast_ofNat,mul_one,mul_zero,add_zero] at he
  rw [spectralCost, split_chunks, shellCost]
  linarith only [he]

theorem paid_scalar (hA : MeasurableSet A) (hd : 0 < density A) (hg : HasGap p A) :
    spectralCost p A + value (evalF p A) baseline + value (T p A) links ≤
      124100000000 + shellCost p A := by
  linarith only [scalar_identity hA hd hg, lines_pos hA hd p, triangle_cost hA hd p]

end
end Track175.ScalarBook
