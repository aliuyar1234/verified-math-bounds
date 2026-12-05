import Polya.GlobalSupport
import Polya.ShellAcceptance

noncomputable section
namespace Polya.GramReplay
open Finset

/-- Weak duality on a Bernstein shell. The raw links give the first
slope. The second slope and the cash term come from adding nonnegative
Gram tests, including the coupled tests shared by adjacent bins. -/
theorem bin_support (b : Basis) (raw adjusted : Fin 3 → Vector) (x : Fin 3 → List ℝ)
    (y : Fin 3 → ℕ → ℝ) (mass vol : Fin 3 → ℝ)
    (hb : ∀ i, MomentBox b (y i) (mass i) (vol i))
    (hr : ∀ i, Represents b (x i) (y i))
    (sizes : ∀ i, (raw i).length=b.rows.length ∧ (adjusted i).length=b.rows.length)
    (noCash : ∀ i, (support b (raw i)).1=0)
    (positiveTests : 0 ≤ ∑ i, (rawValue (adjusted i) (x i) - rawValue (raw i) (x i))) :
    b.scale*(∑ i, rawValue (raw i) (x i)) ≤ ∑ i, ((support b (raw i)).2:ℝ)*mass i ∧
    b.scale*(∑ i, rawValue (raw i) (x i)) ≤
      (∑ i, ((support b (adjusted i)).1:ℝ)*vol i) + ∑ i, ((support b (adjusted i)).2:ℝ)*mass i := by
  have lower (i) := modal_support (raw i) (hb i)
  have upper (i) := modal_support (adjusted i) (hb i)
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := lower i
    rw [hr i _ (sizes i).1,noCash i] at h
    simpa using h
  · rw [Finset.sum_sub_distrib] at positiveTests
    apply (mul_le_mul_of_nonneg_left (sub_nonneg.mp positiveTests) (Nat.cast_nonneg b.scale)).trans
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← hr i _ (sizes i).2]
    exact upper i

end Polya.GramReplay

