import Grothendieck.AngularError
import Grothendieck.RationalHelper
import Grothendieck.FiniteGain
import Mathlib.Analysis.Real.Pi.Bounds

open Finset
namespace Grothendieck.Harmonic

structure Affine where
  constant : ℚ
  slope : ℚ

def Affine.atRat (a : Affine) (x : ℚ) : ℚ := a.constant+x*a.slope
noncomputable def Affine.atPi (a : Affine) : ℝ := a.constant+Real.pi*(a.slope:ℝ)
def piLo : ℚ := 314159265358979323846/10^20
def piHi : ℚ := 314159265358979323847/10^20
def Affine.bound (a : Affine) : ℚ := max |a.atRat piLo| |a.atRat piHi|

theorem Affine.bound_correct (a : Affine) : |a.atPi|≤(a.bound:ℝ) := by
  have hl : (piLo:ℝ)≤Real.pi := by
    convert! Real.pi_gt_d20.le using 1
    norm_num [piLo]
  have hh : Real.pi≤(piHi:ℝ) := by
    convert! Real.pi_lt_d20.le using 1
    norm_num [piHi]
  have b₁ : |(a.constant:ℝ)+(piLo:ℝ)*(a.slope:ℝ)|≤(a.bound:ℝ) := by
    exact_mod_cast (le_max_left |a.atRat piLo| |a.atRat piHi|)
  have b₂ : |(a.constant:ℝ)+(piHi:ℝ)*(a.slope:ℝ)|≤(a.bound:ℝ) := by
    exact_mod_cast (le_max_right |a.atRat piLo| |a.atRat piHi|)
  rw [abs_le] at b₁ b₂ ⊢
  unfold Affine.atPi
  rcases le_total 0 (a.slope:ℝ) with hs|hs
  · exact ⟨b₁.1.trans (add_le_add_right (mul_le_mul_of_nonneg_right hl hs) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right hh hs) _).trans b₂.2⟩
  · exact ⟨b₂.1.trans (add_le_add_right (mul_le_mul_of_nonpos_right hh hs) _),
      (add_le_add_right (mul_le_mul_of_nonpos_right hl hs) _).trans b₁.2⟩

noncomputable def rowModel (t : RadialInput) (k : ℕ) : Row → Affine
  | .helper cs => ⟨0,helperFactor cs false (2*k+1)⟩
  | .angular p q neg s => ⟨angularCenter t s p q neg (2*k+1),0⟩

noncomputable def activeModel (t : RadialInput) (r : Row) (k : ℕ) : Affine :=
  if k<r.count then rowModel t k r else ⟨0,0⟩

noncomputable def mixedModel (t : RadialInput) (k : ℕ) : Affine :=
  ⟨∑ i, weight i*(activeModel t (rows i) k).constant,
   ∑ i, weight i*(activeModel t (rows i) k).slope⟩

noncomputable def tailModel : Row → Affine
  | .helper cs => ⟨1,-∑ k∈range 360,helperFactor cs true (2*k+1)⟩
  | .angular p _ _ _ => ⟨if p=3/40 then 86/100000000 else 856/100000000,0⟩

private theorem tail_correct (r : Row) : r.tailBudget=(tailModel r).atPi := by
  cases r with
  | helper cs =>
    simp only [Row.tailBudget,tailModel,Affine.atPi,composed_factor,Rat.cast_one,Rat.cast_neg,Rat.cast_sum,
      mul_neg,← Finset.mul_sum,sub_eq_add_neg]
  | angular p q neg s =>
    by_cases h : p=3/40 <;> simp only [Row.tailBudget,tailModel,Affine.atPi,h,↓reduceIte,
      Rat.cast_zero,mul_zero,add_zero,Rat.cast_div,Rat.cast_ofNat]

private theorem model_error (t : RadialInput) (r : Row) (hr : r.Valid) {k : ℕ} (hk : k≤609) :
    ‖(if k<r.count then r.odd k else 0)-((activeModel t r k).atPi:ℂ)‖≤29/10^11 := by
  unfold activeModel
  by_cases h : k<r.count
  · rw [ite_eq_left h,ite_eq_left h]
    cases r with
    | helper cs => norm_num [Row.odd,helper_factor,rowModel,Affine.atPi]
    | angular p q neg s =>
      obtain ⟨hp,hp',hq,hq'⟩ := hr
      simpa only [Row.odd,rowModel,Affine.atPi,Rat.cast_zero,mul_zero,add_zero,Complex.ofReal_ratCast]
        using angularCenter_error t s ⟨hp,hp'⟩ ⟨hq,hq'⟩ neg (n:=2*k+1) (by omega)
  · rw [ite_eq_right h,ite_eq_right h]
    norm_num [Affine.atPi]

private theorem prefix_model (t : RadialInput) {k : ℕ} (hk : k≤609) :
    ‖prefixAt k‖≤((mixedModel t k).bound:ℝ)+29/10^11 := by
  let c (i : Fin 17) : ℂ := if k<(rows i).count then (rows i).odd k else 0
  let m (i : Fin 17) : ℝ := (activeModel t (rows i) k).atPi
  have he : (mixedModel t k).atPi=∑ i, (weight i:ℝ)*m i := by
    simp only [mixedModel,Affine.atPi,m,Rat.cast_sum,Rat.cast_mul,mul_add,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hd : ‖prefixAt k-((mixedModel t k).atPi:ℂ)‖≤29/10^11 := by
    rw [he]
    change ‖(∑ i, (weight i:ℂ)*c i)-_‖≤_
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast,← sum_sub_distrib,← mul_sub]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i, (weight i:ℝ)*(29/10^11) := sum_le_sum fun i _ => by
        have hpos : 0≤(weight i:ℝ) := by exact_mod_cast nonneg_weight i
        rw [norm_mul,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (model_error t (rows i) (rows_valid i) hk) hpos
      _ = 29/10^11 := by
        rw [← sum_mul,← Rat.cast_sum]
        have hw : ∑ i,weight i=1 := by decide +kernel
        rw [hw,Rat.cast_one,one_mul]
  have hnorm := norm_add_le (prefixAt k-((mixedModel t k).atPi:ℂ)) ((mixedModel t k).atPi:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hnorm
  linarith [(mixedModel t k).bound_correct]

noncomputable def rationalDebt (t : RadialInput) : ℚ :=
  (∑ k∈range 609,(mixedModel t (k+1)).bound) +
  ∑ i,weight i*(tailModel (rows i)).bound + 609*(29/10^11)

theorem rationalDebt_correct (t : RadialInput) : finiteDebt≤(rationalDebt t:ℝ) := by
  have hp := sum_le_sum (s:=range 609) (fun k hk =>
    prefix_model t (k:=k+1) (by have := mem_range.mp hk; omega))
  rw [sum_add_distrib] at hp
  have ht := sum_le_sum (s:=univ) (fun (i : Fin 17) _ =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (tailModel (rows i)).bound_correct)
      (by exact_mod_cast nonneg_weight i : 0≤(weight i:ℝ)))
  simp only [← tail_correct] at ht
  simp only [rationalDebt,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,finiteDebt]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hp
  linarith

end Grothendieck.Harmonic
