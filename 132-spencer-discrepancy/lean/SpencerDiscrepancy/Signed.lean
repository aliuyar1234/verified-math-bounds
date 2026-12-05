import SpencerDiscrepancy.Face
import SpencerDiscrepancy.Reduction
import SpencerDiscrepancy.Dual

/-! Signed rows convert the maximum row score to an absolute discrepancy. -/

namespace SpencerDiscrepancy

open Face Finset

noncomputable section

abbrev Rows (n : ℕ) := Fin n × Bool

def row {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Rows n) (j : Fin n) : ℝ :=
  if i.2 then A i.1 j else -A i.1 j

def scores {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Rows n) := dot (row A i) x

theorem row_abs {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, |A i j| ≤ 1) :
    ∀ i j, |row A i j| ≤ 1 := by
  rintro ⟨i,b⟩ j
  cases b <;> simpa [row] using hA i j

theorem scores_pair {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    scores A x (i,true) = dot (A i) x ∧ scores A x (i,false) = -dot (A i) x := by
  simp [scores,row,dot]

theorem signed_sum {n : ℕ} (f : Rows n → ℝ) :
    ∑ i, f i = ∑ i : Fin n, (f (i,true)+f (i,false)) := by
  rw [Fintype.sum_prod_type]
  simp

theorem scores_continuous {n : ℕ} (A : Fin n → Fin n → ℝ) :
    Continuous (scores A) := continuous_pi fun i ↦ dot_continuous (row A i)

theorem signed_potential_continuous {n : ℕ} (A : Fin n → Fin n → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (clock : (Fin n → ℝ) → ℝ) {K : Set (Fin n → ℝ)}
    (hc : ContinuousOn clock K) (hp : ∀ x ∈ K, 0 < clock x) :
    ContinuousOn (fun x ↦ Dual.potential f (scores A x) (clock x)) K := by
  rw [continuousOn_iff_continuous_domRestrict] at *
  let T (x : K) : (Rows n → ℝ) × Set.Ioi (0 : ℝ) := (scores A x,⟨clock x,hp x x.property⟩)
  have ht : Continuous T :=
    ((scores_continuous A).comp continuous_subtype_val).prodMk (hc.subtype_mk _)
  exact (Dual.continuous_potential f hf).comp ht

theorem signing_of_signed {n : ℕ} {A : Fin n → Fin n → ℝ} (e : Fin n → Bool) {C : ℝ}
    (h : ∀ i, scores A (fun j ↦ sign (e j)) i ≤ C) : HasSigning A C := by
  refine ⟨fun j ↦ sign (e j), fun j ↦ by cases hb : e j <;> simp [sign,hb], fun i ↦ ?_⟩
  apply abs_le.mpr
  have hp := h (i,true)
  have hn := h (i,false)
  rw [(scores_pair _ _ _).1] at hp
  rw [(scores_pair _ _ _).2] at hn
  exact ⟨neg_le.mp hn,hp⟩

end
end SpencerDiscrepancy
