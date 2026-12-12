module

public import FEI.Entropy

/-! Conditional entropy on the mask cube. The masses need not sum to one. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real
open scoped Classical
variable {a b : Cube}

def entropy (p : Fn a) := (∑ s, ent (p s)) - ent (∑ s, p s)

/-- Sum, over all mask bits, of the entropy of that bit conditional
on the values of all the others, with no normalization of total mass. -/
def conditional : (a : Cube) → Fn a → ℝ
  | unit, _ => 0
  | bit, p => entropy p
  | pair a b, p => (∑ t, conditional a (fun s => p (s,t))) +
      ∑ s, conditional b (fun t => p (s,t))

private theorem kl_cell {x u v m : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (hv : x ≤ v)
    (hm : 0 ≤ m) (hm' : x ≤ m) :
    ent x + x * log u + x * log v - x * log m ≤ u*v/m - x := by
  rcases hx.eq_or_lt with hh|hh
  · rw [← hh] at hu hv ⊢
    simpa [ent] using div_nonneg (mul_nonneg hu hv) hm
  have hp := hh.trans_le hu
  have hq := hh.trans_le hv
  have hr := hh.trans_le hm'
  have H := log_le_sub_one_of_pos (show 0 < (u*v/m)/x by positivity)
  rw [log_div (by positivity) hh.ne',log_div (by positivity) hr.ne',log_mul hp.ne' hq.ne'] at H
  have he := mul_le_mul_of_nonneg_left H hx
  rw [mul_sub x (u*v/m/x),mul_div_cancel₀ _ hh.ne'] at he
  unfold ent
  linarith only [he]

private theorem matrix_entropy (p : Fn (a ⊗ᶜ b)) (hn : ∀ s, 0 ≤ p s) :
    (∑ t, entropy (a := a) (fun s => p (s,t))) +
      (∑ s, entropy (a := b) (fun t => p (s,t))) ≤ entropy p := by
  let R : Fn a := fun s => ∑ t : b.X, p (s,t)
  let C : Fn b := fun t => ∑ s : a.X, p (s,t)
  let m := ∑ x, p x
  have hr : ∑ s, R s = m := (sum_pair p).symm
  have hc : ∑ t, C t = m := by unfold C; rw [sum_comm]; exact hr
  have hm : 0 ≤ m := sum_nonneg fun x _ => hn x
  have hu (s : a.X) (t : b.X) : p (s,t) ≤ R s :=
    single_le_sum (f := fun z => p (s,z)) (fun _ _ => hn _) (mem_univ t)
  have hv (s : a.X) (t : b.X) : p (s,t) ≤ C t :=
    single_le_sum (f := fun z => p (z,t)) (fun _ _ => hn _) (mem_univ s)
  have hw (s : a.X) (t : b.X) : p (s,t) ≤ m :=
    single_le_sum (f := p) (fun _ _ => hn _) (mem_univ (s,t))
  have he : (∑ s : a.X, ∑ t : b.X,
      (ent (p (s,t)) + p (s,t) * log (R s) + p (s,t) * log (C t) -
        p (s,t) * log m)) ≤ ∑ s : a.X, ∑ t : b.X, (R s * C t / m - p (s,t)) :=
    sum_le_sum fun s _ => sum_le_sum fun t _ => kl_cell (hn _) (hu s t) (hv s t) hm (hw s t)
  have hi : (∑ s : a.X, ∑ t : b.X, R s * C t / m) = m := by
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hc,hr]
    by_cases h : m = 0
    · simp [h]
    field_simp
  have hj : (∑ s : a.X, ∑ t : b.X, p (s,t) * log (C t)) = -∑ t, ent (C t) := by
    rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    rw [← sum_mul,ent,neg_mul,neg_neg]
  have hk : (∑ s : a.X, ∑ t : b.X, p (s,t) * log (R s)) = -∑ s, ent (R s) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro s _
    rw [← sum_mul,ent,neg_mul,neg_neg]
  have hl : (∑ s : a.X, ∑ t : b.X, p (s,t) * log m) = -ent m := by
    simp only [← sum_mul,← sum_pair p,ent,neg_mul,neg_neg]
    rfl
  simp only [sum_sub_distrib,sum_add_distrib] at he
  rw [hi,hj,hk,hl,← sum_pair p] at he
  unfold entropy
  rw [sum_sub_distrib,sum_sub_distrib,sum_comm,sum_pair (a := a) (b := b)]
  change ((∑ s : a.X, ∑ t : b.X, ent (p (s,t))) - ∑ t, ent (C t)) +
    ((∑ s : a.X, ∑ t : b.X, ent (p (s,t))) - ∑ s, ent (R s)) ≤
    (∑ s : a.X, ∑ t : b.X, ent (p (s,t))) - ent m
  unfold m at *
  linarith only [he]

theorem conditional_le (p : Fn a) (hn : ∀ s, 0 ≤ p s) : conditional a p ≤ entropy p := by
  induction a with
  | unit => rw [conditional,entropy,sum_unit,sum_unit,_root_.sub_self]
  | bit => exact le_rfl
  | pair a b ha hb =>
    rw [conditional]
    exact le_trans (add_le_add (sum_le_sum fun _ _ => ha _ (fun _ => hn _))
      (sum_le_sum fun _ _ => hb _ (fun _ => hn _))) (matrix_entropy p hn)

end FEI
