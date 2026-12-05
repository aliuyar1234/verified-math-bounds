import Grothendieck.AngularCoefficients
import Grothendieck.CellProjection

open MeasureTheory Set
open scoped ComplexConjugate

namespace Grothendieck.Harmonic

def edge (i : Fin 97) : ℚ := (edges[i.val]?.getD 0 : ℕ)/1024

private theorem edge_mono : StrictMono edge := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

def interval (i : Fin 96) := Ico (edge i.castSucc : ℝ) (edge i.succ : ℝ)

private theorem separate {i j : Fin 96} {r : ℝ} (hi : r ∈ interval i) (hj : r ∈ interval j) : i=j := by
  have f {k l : Fin 96} (h : k<l) : (edge k.succ : ℝ) ≤ edge l.castSucc := by
    exact_mod_cast edge_mono.monotone (show k.succ ≤ l.castSucc from h)
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge ((f h).trans hj.1)) hi.2)
  · exact h
  · exact False.elim ((not_lt_of_ge ((f h).trans hi.1)) hj.2)

private def dirs (shifts : Array ℤ) (i j : Fin 96) :=
  coefficients (index edges i.val (shifts[j.val]?.getD 0))

private def negative (shifts : Array ℤ) (j : Fin 96) := decide (shifts[j.val]?.getD 0 < 0)

def coefficient (shifts : Array ℤ) (i j : Fin 96) (k : Fin 97) : ℚ :=
  fourierNumber (dirs shifts i j) (negative shifts j) k.val

def mode (k : Fin 97) : ℤ := (k.val : ℤ)-48

noncomputable def piece (shifts : Array ℤ) (i j : Fin 96) (p : ℂ × ℂ) : ℂ :=
  ∑ k : Fin 97, (coefficient shifts i j k : ℂ) *
    (cellMode (edge i.castSucc) (edge i.succ) (mode k) p.1 *
     cellMode (edge j.castSucc) (edge j.succ) (1-mode k) p.2)

noncomputable def binnedRule (shifts : Array ℤ) (p : ℂ × ℂ) : ℂ :=
  ∑ i : Fin 96, ∑ j : Fin 96, piece shifts i j p

theorem binnedRule_measurable (s : Array ℤ) : Measurable (binnedRule s) := by
  unfold binnedRule piece
  fun_prop

private theorem sum_one_interval {r : ℝ} (f : Fin 96 → ℂ) (h : ∀ i, r ∉ interval i → f i=0)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ i, ‖f i‖ ≤ b) : ‖∑ i, f i‖ ≤ b := by
  by_cases hx : ∃ i, r ∈ interval i
  · obtain ⟨i,hi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact hbound i
    · intro j _ hj
      exact h _ (fun hmem => hj (separate hmem hi))
  · simpa only [Finset.sum_eq_zero (fun i _ => h i (fun hi => hx ⟨i,hi⟩)),norm_zero] using hb

private theorem piece_zero_left (s : Array ℤ) {i j} {p : ℂ × ℂ} (h : ‖p.1‖ ∉ interval i) : piece s i j p=0 := by
  change ¬ ‖p.1‖ ∈ Ico _ _ at h
  simp [piece,cellMode,h]

private theorem piece_zero_right (s : Array ℤ) {i j} {p : ℂ × ℂ} (h : ‖p.2‖ ∉ interval j) : piece s i j p=0 := by
  change ¬ ‖p.2‖ ∈ Ico _ _ at h
  simp [piece,cellMode,h]

private theorem piece_norm (s : Array ℤ) (i j : Fin 96) (p : ℂ × ℂ) : ‖piece s i j p‖ ≤ 1 := by
  by_cases hi : ‖p.1‖ ∈ interval i
  swap
  · simp [piece_zero_left s hi]
  by_cases hj : ‖p.2‖ ∈ interval j
  swap
  · simp [piece_zero_right s hj]
  let a := Cell.unitPhase p.1
  let b := Cell.unitPhase p.2
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simp [b,Cell.unitPhase_norm])
  have hunit : ‖a/b‖=1 := by simp [a,b,Cell.unitPhase_norm]
  let c := dirs s i j
  have hlen : c.length=33 := coefficients_length _
  let f := if negative s j then -response c (-(a/b)) else response c (a/b)
  have he : f = ∑ k : Fin 97, (fourierNumber c (negative s j) k.val : ℂ) * (a/b)^((k.val:ℤ)-48) := by
    rw [← angularNumerator_length hlen]
    exact response_fourier hlen _ hunit
  have rel (l : ℤ) : a^l*b^(1-l)=b*(a/b)^l := by
    rw [zpow_sub₀ hb,div_zpow,zpow_one]
    ring
  have hp : piece s i j p=b*f := by
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold interval at hi hj
    simp only [cellMode,hi,hj,ite_true]
    change _*(a^(mode k)*b^(1-mode k))=_
    rw [rel]
    dsimp [coefficient,mode,c]
    ring
  rw [hp,norm_mul,show ‖b‖=1 from Cell.unitPhase_norm _,one_mul]
  have hc : bounded c = true := coefficients_bounded _
  dsimp only [f]
  split
  · simp only [norm_neg]
    exact response_norm _ hc (by simpa using hunit : ‖-(a/b)‖=1)
  · exact response_norm _ hc hunit

theorem binnedRule_norm (s : Array ℤ) (p : ℂ × ℂ) : ‖binnedRule s p‖ ≤ 1 := by
  apply sum_one_interval (r := ‖p.1‖) _ _ _ zero_le_one
  · intro i
    exact sum_one_interval (r := ‖p.2‖) _ (fun _ h => piece_zero_right _ h) _ zero_le_one (fun j => piece_norm s i j p)
  · intro i h
    exact Finset.sum_eq_zero fun j _ => piece_zero_left _ h

theorem binnedRule_charge (s : Array ℤ) (u : Circle) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    binnedRule s (u*z,u*w)=u*binnedRule s (z,w) := by
  simp only [binnedRule,piece,cellMode_charge _ _ _ u hz,cellMode_charge _ _ _ u hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have h : (u:ℂ)^(mode k)*(u:ℂ)^(1-mode k)=u := by
    rw [← zpow_add₀ (Circle.coe_ne_zero u),add_sub_cancel,zpow_one]
  linear_combination (norm := ring_nf)
    (coefficient s i j k : ℂ) * cellMode (edge i.castSucc) (edge i.succ) (mode k) z *
      cellMode (edge j.castSucc) (edge j.succ) (1-mode k) w * h

theorem edge_nonneg (i : Fin 97) : 0 ≤ edge i := by unfold edge; positivity

theorem edge_increasing (i : Fin 96) : edge i.castSucc ≤ edge i.succ :=
  edge_mono.monotone (show i.castSucc ≤ i.succ from Nat.le_succ i.val)

end Grothendieck.Harmonic
