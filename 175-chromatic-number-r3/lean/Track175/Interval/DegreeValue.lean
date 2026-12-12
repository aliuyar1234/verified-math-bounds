module

public import Track175.Interval.MatrixLink
public import Track175.Interval.SlopeError

@[expose] public section

namespace Track175.Interval.Exact
open ScalarBook Gram Record Bessel Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def rate (r : ℕ) := rList.idxOf r

theorem rate_link : ∀ i : Fin 19, rate (radiusAt i) = 20-i.val := by decide +kernel

noncomputable section

def atom (y : ℕ) : Atom → ℝ
  | .scalar _ => 0
  | .pair l r s => approx y l (rate r) * approx y l (rate s)
  | .mixed l r => approx y l (rate r) * approx y l 1
  | .square l => approx y l 1 ^ 2

def amount (y : ℕ) (q : Term) := q.2 * atom y q.1

def form (y l i j : ℕ) :=
  (net l i j:ℝ) * approx y l (20-i) * approx y l (20-j)

theorem form_sym (y l : ℕ) : Sym (form y l) := by
  intro i j
  rw [form,form,net,net,rowAt_symm _ i j,rowAt_symm _ i j]
  ring

theorem amount_one (y : ℕ) (a : Atom) (c : ℤ) :
    addUp (amount y) (signedTerm a c) = (c:ℝ)*atom y a := by
  unfold signedTerm
  split
  · rename_i h; simp [h,addUp]
  · simp [amount,addUp]

theorem net_edge {l i : ℕ} (hl : l < 135) (hi : i < 20) :
    net l i 19 = factor l * rowAt (Words.degreeMatrix l) i 19 := by
  have he := List.all_eq_true.mp parity_edge l (List.mem_range.mpr hl)
  rw [net,of_decide_eq_true (List.all_eq_true.mp he i (List.mem_range.mpr hi)),sub_zero]

theorem amount_row {l i : ℕ} (hl : l < 135) (hi : i < 19) (y : ℕ) :
    addUp (amount y) (rowAtoms l i) =
      (∑ j ∈ range (i+1), (if i = j then 1 else 2:ℝ) * form y l i j) + 2*form y l i 19 := by
  rw [rowAtoms,add_append,addUp_flat,← range_list,amount_one]
  have hr : rate (radiusAt i) = 20-i := rate_link ⟨i,hi⟩
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hu := mem_range.mp hj
    have hs : rate (radiusAt j) = 20-j := rate_link ⟨j,by omega⟩
    rw [amount_one,atom,hr,hs,form,net,pairCoeff]
    push_cast
    split <;> ring
  · rw [atom,hr,form,net_edge hl (by omega),show 20-19 = 1 by decide]
    push_cast
    ring

theorem amount_degree {l : ℕ} (hl : l < 135) (y : ℕ) :
    addUp (amount y) (degreeAtoms l) = ∑ j ∈ range 20, ∑ i ∈ range 20, form y l i j := by
  conv_rhs => rw [sum_comm]
  rw [degreeAtoms,add_append,addUp_flat,← range_list,addUp,addUp,add_zero,← lower_sum _ (form_sym y l),
    show (20:ℕ) = 19+1 by rfl,sum_range_succ (n := 19),sum_range_succ (n := 19)
      (f := fun i => (if 19 = i then 1 else 2:ℝ)*form y l 19 i)]
  have he (i : ℕ) (hi : i ∈ range 19) := amount_row hl (mem_range.mp hi) y
  rw [sum_congr rfl he,Finset.sum_add_distrib,add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  rw [ite_eq_left rfl,one_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (mem_range.mp hi).ne',form_sym y l 19 i]
  · rw [amount,atom,form,net_edge hl (by decide)]
    simp only [show 20-19 = 1 by decide]
    ring

theorem amount_all (y : ℕ) :
    addUp (addUp (addUp (amount y))) shellChunks =
      ∑ l ∈ range 135, ∑ j ∈ range 20, ∑ i ∈ range 20, form y l i j := by
  have he (s : List (List (List Term))) :
      addUp (addUp (addUp (amount y))) s = addUp (addUp (amount y)) s.flatten := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.flatten_cons,addUp,ih]
      simp only [addUp_list,List.map_append,List.sum_append]
  rw [he,shell_eq,collection,addUp_list,List.map_map,← range_list]
  exact sum_congr rfl fun _ hi => amount_degree (mem_range.mp hi) y

end
end Track175.Interval.Exact
