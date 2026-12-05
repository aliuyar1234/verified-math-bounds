import Grothendieck.BinnedMoments
import Grothendieck.Laguerre

open Finset
namespace Grothendieck.Harmonic

/-- At fixed total degree, a given angular mode singles out at most one Wick exponent. -/
def splits (n : ℕ) (m : ℤ) : Option (Fin (n+1)) :=
  let u := ((n:ℤ)-m).toNat/2
  if h : u<n+1 ∧ m+u-(n-u:ℕ)=0 then some ⟨u,h.1⟩ else none

theorem splits_iff (n : ℕ) (m : ℤ) (i : Fin (n+1)) :
    splits n m=some i ↔ m+i.val-(n-i.val:ℕ)=0 := by
  have := i.isLt
  unfold splits
  dsimp only
  split
  · simp only [Option.some.injEq,Fin.ext_iff]
    omega
  · simp only [reduceCtorEq,false_iff]
    omega

noncomputable def projectionMode (s : Array ℤ) (k : Fin 97) (a b c d : ℕ) : ℝ :=
  ∑ i : Fin 96, ∑ j : Fin 96, (coefficient s i j k:ℝ)*
    (wickCell (edge i.castSucc) (edge i.succ) a b * wickCell (edge j.castSucc) (edge j.succ) c d)

private theorem full_projection (s : Array ℤ) {a b c d : ℕ} (k : Fin 97)
    (h : mode k+a-b=0) (h' : 1-mode k+c-d=0) :
    binProjection s a b c d=projectionMode s k a b c d := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp only [binMoment,h,h',ite_true]
  · intro l _ hl
    have hx : mode l+a-b≠0 := by
      intro hx; apply hl; apply Fin.ext; unfold mode at *; omega
    simp only [binMoment,ite_eq_right hx,zero_mul,mul_zero]

private theorem no_projection (s : Array ℤ) {a b c d : ℕ}
    (h : ∀ k : Fin 97, ¬(mode k+a-b=0 ∧ 1-mode k+c-d=0)) : binProjection s a b c d=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  rcases not_and_or.mp (h k) with hh|hh <;> simp only [binMoment,ite_eq_right hh,zero_mul,mul_zero]

private theorem split_energy (s : Array ℤ) (a b c d : ℕ) :
    projectionEnergy (binnedRule s) a b c d = ∑ k : Fin 97,
      if mode k+a-b=0 ∧ 1-mode k+c-d=0 then (projectionMode s k a b c d)^2 else 0 := by
  rw [binnedRule_energy]
  by_cases h : ∃ k : Fin 97, mode k+a-b=0 ∧ 1-mode k+c-d=0
  · obtain ⟨k,hk⟩ := h
    rw [full_projection s k hk.1 hk.2,sum_eq_single_of_mem k (mem_univ _),ite_eq_left hk]
    intro l _ hl
    rw [ite_eq_right]
    intro hh; apply hl; apply Fin.ext; unfold mode at *; omega
  · push Not at h
    have hh (k : Fin 97) : ¬(mode k+a-b=0 ∧ 1-mode k+c-d=0) := by
      rintro ⟨h₁,h₂⟩; exact h k h₁ h₂
    simp only [no_projection s hh,hh,ite_false,sum_const_zero,zero_pow (by decide : 2≠0)]

noncomputable def oneMode (s : Array ℤ) (k : Fin 97) (D E : ℕ) : ℝ :=
  match splits D (mode k),splits E (1-mode k) with
  | some i,some j => ((D.choose i.val:ℝ)/D.factorial)*((E.choose j.val:ℝ)/E.factorial)*
    (projectionMode s k i.val (D-i.val) j.val (E-j.val))^2
  | _,_ => 0

private theorem sum_match {n : ℕ} (m : ℤ) (v : Fin (n+1) → ℝ) :
    (∑ i, if m+i.val-(n-i.val:ℕ)=0 then v i else 0)=
    (match splits n m with | none => 0 | some i => v i) := by
  cases h : splits n m with
  | none =>
    apply sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro hh
    have he := (splits_iff n m i).2 hh
    rw [h] at he; contradiction
  | some i =>
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left ((splits_iff n m i).1 h)]
    intro j _ hj
    rw [ite_eq_right]
    intro hh
    have he := (splits_iff n m j).2 hh
    rw [h] at he; exact hj (Option.some.inj he).symm

theorem spectral_row (s : Array ℤ) (D E : ℕ) :
    (∑ i∈range (D+1), ∑ j∈range (E+1), ((D.choose i:ℝ)/D.factorial)*((E.choose j:ℝ)/E.factorial)*
      projectionEnergy (binnedRule s) i (D-i) j (E-j)) = ∑ k : Fin 97, oneMode s k D E := by
  simp_rw [split_energy,Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  conv_lhs =>
    enter [2,i]
    rw [← Fin.sum_univ_eq_sum_range,Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro k _
  let f (i : Fin (D+1)) (j : Fin (E+1)) := ((D.choose i.val:ℝ)/D.factorial)*((E.choose j.val:ℝ)/E.factorial)*
      (projectionMode s k i.val (D-i.val) j.val (E-j.val))^2
  have he (i : Fin (D+1)) : (∑ j : Fin (E+1), ((D.choose i.val:ℝ)/D.factorial)*((E.choose j.val:ℝ)/E.factorial)*
      (if mode k+i.val-(D-i.val:ℕ)=0 ∧ 1-mode k+j.val-(E-j.val:ℕ)=0 then (projectionMode s k i.val (D-i.val) j.val (E-j.val))^2 else 0)) =
      if mode k+i.val-(D-i.val:ℕ)=0 then (match splits E (1-mode k) with | none => 0 | some j => f i j) else 0 := by
    by_cases h : mode k+i.val-(D-i.val:ℕ)=0
    · simp only [h,true_and,ite_true,mul_ite,mul_zero]
      exact sum_match _ _
    · simp [h]
  simp_rw [he,sum_match]
  unfold oneMode
  cases splits D (mode k) <;> cases splits E (1-mode k) <;> rfl

end Grothendieck.Harmonic
