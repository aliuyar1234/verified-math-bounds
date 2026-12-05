import Polya.ShellAcceptance

noncomputable section
namespace Polya.Bernstein
open Finset

/-- On an inverse-radius tail bin the constants vanish. The certified
slope already includes the common error of the global dual expression. -/
theorem outside_enclosure (gs ls : ℕ) (lim : Limits) (k : ℕ) (hk : lim.count≤k)
    (g : Geometry) (res : LocalResult) (s t : ℕ × ℕ)
    (ok : shellOK gs ls lim k g res s t = true)
    (m income : Fin 3 → ℝ) (hm : ∀ i, 0≤m i)
    (gain : ∀ i : Fin 3, income i ≤
      ((res.bounds[i.val]!.2:Int):ℝ)/(g.scale*(ls:ℝ)*den)*m i) :
    (∀ i : Fin 3, res.bounds[i.val]!.1=0) ∧
    ∑ i, income i ≤ (1-(lim.charge:ℝ)/unit-(lim.globalError:ℝ)/(gs*(den:ℝ)))*∑ i, m i := by
  have H := ok
  simp only [shellOK,show ¬ k<lim.count from Nat.not_lt.mpr hk,if_false,Bool.and_eq_true_iff,
    decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true_iff] at H
  obtain ⟨⟨⟨⟨_,_⟩,nb⟩,_⟩, all⟩ := H
  have per (i : Fin 3) := Array.all_eq_true.mp all i.val (by omega)
  constructor
  · intro i
    have hh := per i
    simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at hh
    simpa [getElem!_pos res.bounds i.val (by omega : i.val<res.bounds.size)] using hh.1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (gain i).trans (mul_le_mul_of_nonneg_right _ (hm i))
    have hh := per i
    simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at hh
    have hc := (Rat.cast_le (K:=ℝ)).mpr hh.2
    push_cast at hc
    rw [getElem!_pos res.bounds i.val (by omega : i.val<res.bounds.size)]
    linarith

/-- Combining the global residual with the tail estimate gives the
single budget in the finite program. Tail kinetic mass is at most M. -/
theorem combine_global_tail {M weighted cash gain tail charge err : ℝ}
    (tailWeight : weighted≤M) (errPos : 0≤1-charge-err)
    (global : (1-err)*M≤cash+gain+tail) (cut : tail≤(1-charge-err)*weighted) :
    charge*M≤cash+gain := by
  have h := mul_le_mul_of_nonneg_left tailWeight errPos
  linarith

end Polya.Bernstein

