import Mathlib.Tactic

namespace Polya

/-- Translating the Fourier variable by h along coordinate a changes the
squared radius y to y + 2ah + h². The coefficients are the velocity and
one half of the directional Hessian. -/
theorem plate_symbol_translate (y a h : ℝ) :
    (y+2*a*h+h^2)^2 =
    y^2 + (4*y*a)*h + (2*y+4*a^2)*h^2 + (4*a)*h^3+h^4 := by ring

theorem buckling_symbol_translate (y a h : ℝ) :
    (2*(y+2*a*h+h^2)-1)^2 =
    (2*y-1)^2 + (16*y-8)*a*h + (8*y-4+16*a^2)*h^2 + 16*a*h^3+4*h^4 := by ring

theorem coordinate_symbol_traces {n : ℕ} (a : Fin n → ℝ) :
    let y := ∑ i, (a i)^2
    (∑ i, (2*y+4*(a i)^2)) = 2*((n:ℝ)+2)*y ∧
    (∑ i, (8*y-4+16*(a i)^2)) = 8*((n:ℝ)+2)*y-4*n := by
  intro y
  constructor <;> simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] <;> rw [← Finset.mul_sum] <;> dsimp [y] <;> ring

/-- Pair the two orientations of each low-to-low transition. This identity
also covers equal energies because the undivided polynomial identity is used. -/
theorem low_transition_exchange {ι : Type*} [Fintype ι]
    (x q : ι → ℝ) (D T : ι → ι → ℝ)
    (hD : ∀ i j, q i-q j=(x j-x i)*D i j)
    (hT : ∀ i j, T j i = -T i j) :
    (∑ i, ∑ j, q i*T i j) = (1/2:ℝ)*∑ i, ∑ j, D i j*((x j-x i)*T i j) := by
  have swap : (∑ i, ∑ j, q j*T i j) = -(∑ i, ∑ j, q i*T i j) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, -(q i*T i j) := by
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        rw [hT i j, mul_neg]
      _ = _ := by simp
  have prod : (∑ i, ∑ j, D i j*((x j-x i)*T i j)) =
      (∑ i, ∑ j, q i*T i j) - ∑ i, ∑ j, q j*T i j := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul,hD]
    ring
  rw [prod,swap]
  ring

end Polya

