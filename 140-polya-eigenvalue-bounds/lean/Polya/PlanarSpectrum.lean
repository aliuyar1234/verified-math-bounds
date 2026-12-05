import Polya.RieszCounting
import Polya.Subnormal

noncomputable section
namespace Polya
open Set Filter Topology MeasureTheory Finset

/-- Full planar spectral rows of the two coordinate multiplications.
The diagonal field is the matrix-entry expansion of the self-commutator
of their complex combination in the energy space. -/
structure PlanarRows (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  e : ℕ → ℝ
  pos : ∀ i, 0<e i
  finite : ∀ t, {i | e i≤t}.Finite
  X : ℕ → ℕ → ℝ
  xpos : ∀ i j, 0≤X i j
  sym : ∀ i j, X i j=X j i
  first : ∀ i, HasSum (fun j=>(e j-e i)*X i j) 2
  second : ∀ i, HasSum (fun j=>(e j-e i)^2*X i j) (4*e i)
  J : E →ₗᵢ[ℂ] F
  A : E →L[ℂ] E
  N : F →L[ℂ] F
  basisVector : ℕ → E
  invariant : ∀ u, N (J u)=J (A u)
  normal : N.adjoint ∘L N=N ∘L N.adjoint
  diagonal : ∀ i, HasSum (fun j=>((e i)⁻¹+(e j)⁻¹)*(e j-e i)*X i j)
    (‖A (basisVector i)‖^2-‖A.adjoint (basisVector i)‖^2)

namespace PlanarRows
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (p : PlanarRows E F)

def a (i : ℕ) := ‖p.A (p.basisVector i)‖^2-‖p.A.adjoint (p.basisVector i)‖^2
def transition (i j : ℕ) := ((p.e i)⁻¹+(p.e j)⁻¹)*(p.e j-p.e i)*p.X i j
def below (t : ℝ) : Finset ℕ := (p.finite t).toFinset
def counting (t : ℝ) : ℝ := (p.below t).card

theorem a_nonnegative (i : ℕ) : 0≤p.a i :=
  sub_nonneg.mpr (subnormal_restriction p.J p.A p.N p.invariant p.normal _)

private theorem row_eight (i : ℕ) : HasSum (fun j=>p.e j*p.transition i j) 8 := by
  have ww := ((p.first i).mul_left 2).add ((p.second i).mul_left (p.e i)⁻¹)
  convert ww using 1
  · funext j
    unfold transition
    field_simp [(p.pos i).ne',(p.pos j).ne'] <;> ring
  · field_simp [(p.pos i).ne'] <;> ring

private theorem anti (i j) : p.transition i j = -p.transition j i := by
  unfold transition
  rw [p.sym i j]
  ring

private theorem clipped (R : ℝ) (hr : 0<R) :
    ∑ i ∈ p.below R, (1-p.e i/R)*p.a i ≤ 8/R^2*∑ i ∈ p.below R, (R-p.e i) := by
  let s := p.below R
  have mem (i : ℕ) : i∈s ↔ p.e i≤R := by simp [s,below]
  have rows (i : ↥s) : ∑ j : ↥s, (p.e j-R)*p.transition i j ≤ 8-R*p.a i := by
    have H := (p.row_eight i).sub ((p.diagonal i).mul_left R)
    have H' : HasSum (fun j=>(p.e j-R)*p.transition i j) (8-R*p.a i) := by
      convert H using 1
      · funext j; dsimp [transition]; ring
      · rfl
    rw [Finset.sum_coe_sort s (fun j => (p.e j-R)*p.transition i j)]
    apply sum_le_hasSum s _ H'
    intro j hj
    have h := lt_of_not_ge (fun z=>hj ((mem j).mpr z))
    unfold transition
    exact mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (mul_nonneg (add_nonneg
      (inv_nonneg.mpr (p.pos _).le) (inv_nonneg.mpr (p.pos _).le))
      (sub_nonneg.mpr (((mem i).mp i.2).trans h.le))) (p.xpos _ _))
  have bd := planar_riesz_cut (I:=↥s) (fun i=>p.e i) (fun i=>p.a i) (fun i j=>p.transition i j)
    R hr (fun i=>(mem i).mp i.2) (fun i j=>p.anti i j) rows
  rw [Finset.sum_coe_sort s (fun i => (1-p.e i/R)*p.a i),Finset.sum_coe_sort s (fun i=>R-p.e i)] at bd
  exact bd

private theorem mono_counting : Monotone p.counting := by
  intro t u h
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  simpa [below] using (show {i | p.e i≤t} ⊆ {i | p.e i≤u} from fun i hi=>hi.trans h)

theorem inverse_trace (s : Finset ℕ) {w : ℝ} (hw : 0≤w)
    (weyl : Tendsto (fun t=>p.counting t/t) atTop (𝓝 w)) : ∑ i ∈ s, p.a i ≤ 4*w := by
  have soon : ∀ᶠ (R : ℕ) in atTop, ∀ i∈s, p.e i≤(R:ℝ) :=
    (eventually_all_finset s).mpr (fun i _=>tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  have cut : ∀ᶠ (R : ℕ) in atTop, ∑ i : ↥s, (1-p.e i/(R:ℝ))*p.a i ≤
      8/(R:ℝ)^2*∫ t in (0:ℝ)..(R:ℝ), p.counting t := by
    filter_upwards [soon,eventually_ge_atTop (1:ℕ)] with R hh hp
    have hr : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
    rw [Finset.sum_coe_sort s (fun i => (1-p.e i/(R:ℝ))*p.a i)]
    have sub : s ⊆ p.below R := fun i hi=> by simpa [below] using hh i hi
    apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _=>mul_nonneg
      (sub_nonneg.mpr ((div_le_one hr).mpr (by simpa [below] using hi))) (p.a_nonnegative _))).trans
    apply (p.clipped R hr).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply finite_riesz_bound _ _ _ _ hr.le _ p.mono_counting
    · intro t _
      simp only [Finset.sum_boole]
      apply Nat.cast_le.mpr
      exact Finset.card_le_card (fun i hi=>by
        have h := (Finset.mem_filter.mp hi).2
        simpa [below] using le_of_lt h)
    · intro i hi
      exact ⟨(p.pos _).le,by simpa [below] using hi⟩
  have bd := planar_weyl_trace (I:=↥s) (fun i=>p.e i) (fun i=>p.a i) p.counting p.mono_counting
    (fun _=>Nat.cast_nonneg _) hw weyl cut
  rwa [Finset.sum_coe_sort s p.a] at bd

end PlanarRows
end Polya

