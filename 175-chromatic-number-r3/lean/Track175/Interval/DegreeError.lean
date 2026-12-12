module

public import Track175.Interval.Debit

@[expose] public section

noncomputable section
namespace Track175.Interval.Exact
open ScalarBook Record Bessel
set_option maxHeartbeats 600000

theorem product_error {u v a b r e t d : ℝ} (ha : |u-a| ≤ e) (hb : |v-b| ≤ d)
    (hu : |u| ≤ r) (ht : |b| ≤ t) :
    |u*v-a*b| ≤ r*d+e*t := by
  rw [show u*v-a*b = u*(v-b)+(u-a)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul ha ht (abs_nonneg _) ((abs_nonneg _).trans ha))

variable {k s c y : ℕ}

theorem atom_error (hp : 0 < k) (hk : k ≤ 27248) (ht : trigCheck k s c)
    (hy : shellCheck k s c y) (a : Atom) (ha : useful a) :
    |atom y a - a.eval (k/2)| ≤ charged a / (10:ℝ)^12 := by
  have hn : 135 ≤ rows k := by unfold rows; split <;> decide
  have h₁ (l r : ℕ) (hl : l ≤ 134) (hr : known r) :
      |approx y l (rate r) - j l (r*(k/2)/1000)| ≤ tol := by
    have hh := bessel_error hp hk ht hy hr.1 hr.2.1 hl
    rwa [arg,hr.2.2,show (r:ℝ)*(k/2000:ℝ) = r*(k/2)/1000 by ring] at hh
  have h₂ (l : ℕ) (hl : l ≤ 134) :
      |Bessel.slope l (k/2)| ≤ 3 := by
    have hh := slope_error hp hk ht hy hl
    have hu := approx_bound hy (show l < rows k by omega) (by decide : 1 < m)
    have hm := abs_sub (approx y l 1) (approx y l 1 - Bessel.slope l (k/2))
    rw [sub_sub_cancel] at hm
    unfold slopeTol at hh
    linarith
  cases a with
  | scalar d => simp [useful] at ha
  | pair l r u =>
    simp only [useful,Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨⟨hl,hr⟩,hu⟩ := ha
    rw [atom,Atom.eval]
    exact (product_error (h₁ _ _ hl hr) (h₁ _ _ hl hu) (approx_bound hy
      (by omega) hr.2.1) (j_abs _ _)).trans (by norm_num [charged,tol])
  | mixed l r =>
    simp only [useful,Bool.and_eq_true,decide_eq_true_eq] at ha
    obtain ⟨hl,hr⟩ := ha
    rw [atom,Atom.eval]
    have he := product_error (slope_error hp hk ht hy hl) (h₁ _ _ hl hr)
      (approx_bound hy (by omega) (by decide : 1 < m)) (j_abs _ _)
    rw [mul_comm (approx y l 1),mul_comm (Bessel.slope l _)] at he
    exact he.trans (by norm_num [charged,tol,slopeTol])
  | square l =>
    have hl : l ≤ 134 := of_decide_eq_true ha
    have hh := slope_error hp hk ht hy hl
    rw [atom,Atom.eval,sq,sq]
    exact (product_error hh hh (approx_bound hy (by omega) (by decide : 1 < m))
      (h₂ l hl)).trans (by norm_num [charged,slopeTol])

theorem sum_error {α : Type} {v w : α → ℝ} {a : α → ℕ} {p : α → Bool}
    (h : ∀ q, p q → |v q - w q| ≤ a q / (10:ℝ)^12) (qs : List α) (he : qs.all p) :
    |addUp v qs - addUp w qs| ≤ addUp a qs / (10:ℝ)^12 := by
  induction qs with
  | nil => simp [addUp]
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at he
    simp only [addUp,Nat.cast_add,add_div,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h _ he.1) (ih he.2))

theorem shell_error (hp : 0 < k) (hk : k ≤ 27248) (ht : trigCheck k s c)
    (hy : shellCheck k s c y) :
    |addUp (addUp (addUp (amount y))) shellChunks -
      addUp (addUp (addUp (valueOf (k/2)))) shellChunks| ≤ 300000 := by
  have h (q : Term) (ha : approved q) :
      |amount y q - valueOf (k/2) q| ≤ priced q / (10:ℝ)^12 := by
    rw [amount,valueOf,← mul_sub,abs_mul,priced,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (atom_error hp hk ht hy q.1 ha) (abs_nonneg _)
  have he := sum_error (sum_error (sum_error h)) shellChunks approved_all
  have hb : (↑(addUp (addUp (addUp priced)) shellChunks) : ℝ) ≤ 300000000000000000 := by
    exact_mod_cast price_all
  exact he.trans (by linarith)

end Track175.Interval.Exact
