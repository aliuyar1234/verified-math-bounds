module

public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A divided difference estimate obtained by interleaving zeros. -/
noncomputable section
namespace Track175.Interval
open Real Polynomial Set
set_option maxHeartbeats 550000

theorem next_zeros (s : Finset ℝ) (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, s.card ≤ t.card+1 ∧ ∀ x ∈ t, g x = 0 := by
  classical
  have he (x y : ℝ) : ∃ z, x ∈ s → y ∈ s → x < y → z ∈ Ioo x y ∧ g z = 0 := by
    by_cases h : x ∈ s ∧ y ∈ s ∧ x < y
    · obtain ⟨z,hz',h₀⟩ := exists_deriv_eq_zero h.2.2
        (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
        ((hz x h.1).trans (hz y h.2.1).symm)
      exact ⟨z,fun _ _ _ => ⟨hz',(hd z).deriv.symm.trans h₀⟩⟩
    exact ⟨0,fun hx hy hxy => False.elim (h ⟨hx,hy,hxy⟩)⟩
  choose v hv using he
  let t := ((s ×ˢ s).image fun p => v p.1 p.2).filter (fun x => g x = 0)
  refine ⟨t,Finset.card_le_of_interleaved ?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  intro x hx y hy hxy _
  obtain ⟨hu,hg⟩ := hv x y hx hy hxy
  exact ⟨v x y,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,hg⟩,hu⟩

theorem match_cos (n : ℕ) (a b c : ℝ) (p : ℝ[X]) (s : Finset ℝ)
    (hp : p.natDegree ≤ n) (hs : n < s.card)
    (he : ∀ x ∈ s, p.eval x = a * cos (b*x+c)) :
    |p.coeff n| * (n.factorial:ℝ) ≤ |a| * |b|^n := by
  induction n generalizing a c p s with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
    have hh := he x hx
    conv_lhs at hh => rw [eq_C_of_natDegree_le_zero hp,eval_C]
    simp only [hh,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  | succ n ih =>
    let f := fun x => p.eval x - a * cos (b*x+c)
    let g := fun x => p.derivative.eval x - a*b * cos (b*x+(c+π/2))
    have hd (x : ℝ) : HasDerivAt f (g x) x := by
      convert! (p.hasDerivAt x).sub
        (((((hasDerivAt_id' x).const_mul b).add_const c).cos).const_mul a) using 1
      unfold g
      rw [← add_assoc,cos_add_pi_div_two]
      ring
    obtain ⟨t,ht,hu⟩ := next_zeros s f g hd (fun x hx => sub_eq_zero.mpr (he x hx))
    have hn : p.derivative.natDegree ≤ n := p.natDegree_derivative_le.trans (by omega)
    have hh := ih (a*b) (c+π/2) p.derivative t hn (by omega)
      (fun x hx => sub_eq_zero.mp (hu x hx))
    rw [coeff_derivative,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at hh
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    linarith only [hh]

end Track175.Interval
