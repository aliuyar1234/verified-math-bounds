import MinimumOverlap.Dual.Program
import MinimumOverlap.Dual.Base
import MinimumOverlap.ScalarData

open MeasureTheory
namespace MinimumOverlap.Certificate.Dual
open Terms

private def foldedIndex (i k : Fin 24) := (max i.val k.val) - (min i.val k.val)
private def foldedPairs : Terms := (List.ofFn (fun i : Fin 24 => List.ofFn
  (fun k : Fin 24 => (foldedIndex i k,(1:ℤ))))).flatten

private theorem fold_count : ∀ j : Fin 24, coeff foldedPairs j = centerWeight j := by decide +kernel

/-- The central folded stencil on the 24-fold refined grid. -/
theorem center_smooth {D : ℝ → ℝ} (hm : Measurable D) {K : ℝ} (hb : ∀ t, ‖D t‖ ≤ K)
    (he : ∀ t, D (-t) = D t) (d : ℝ) :
    centerValue (fun i => smoothLag D d i) = 576 * smoothLag D (24*d) 0 := by
  have hfit : fits foldedPairs 24 := by
    intro p hp; obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    dsimp [foldedIndex]; omega
  have H := eval_coeff foldedPairs 24 hfit (fun i => smoothLag D d i)
  simp_rw [fold_count] at H
  simp only [Int.cast_natCast] at H
  change _ = centerValue (fun i => smoothLag D d i) at H
  rw [← H]
  have ref := smooth_refine D hm hb 24 (by decide) d 0
  norm_num only [Nat.cast_ofNat, Nat.reducePow, mul_zero, zero_add] at ref
  rw [ref]
  simp only [eval,foldedPairs,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _; rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro k _
  by_cases hik : i.val ≤ k.val
  · have H := smooth_even hm hb he d (k.val-i.val)
    rw [show (i:ℝ)-(k:ℝ) = -((k:ℝ)-i) by ring,H]
    simp [foldedIndex,max_eq_right hik,min_eq_left hik,Nat.cast_sub hik]
  · have hki := le_of_not_ge hik
    simp [foldedIndex,max_eq_left hki,min_eq_right hki,Nat.cast_sub hki]

private theorem eval_div (s : Terms) (x : ℕ → ℝ) (t : ℝ) :
    eval s (fun j => x j/t) = eval s x/t := by
  induction s with
  | nil => simp [eval]
  | cons p ps ih => simp only [eval,List.map_cons,List.sum_cons,add_div,mul_div_assoc] at *; rw [ih]

def lagDomain (x : ℕ → ℝ) := (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  ∀ m : Move, m.inRange 455 = true → 0 ≤ eval m.terms x

noncomputable def normalizedLag (f : ℝ → ℝ) (d t : ℝ) (i : ℕ) := smoothLag (evenLag f) d i / t

theorem physical_domain {f : ℝ → ℝ} (hf : Measurable f) (hs : Function.support f ⊆ Set.Icc 0 2)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hmass : (∫ x, f x) = 1) {d t : ℝ} (hd : 0 ≤ d)
    (ht : 0 < t) (hmax : ∀ z, correlation f z ≤ t) : lagDomain (normalizedLag f d t) := by
  have hnon (z : ℝ) : 0 ≤ correlation f z := integral_nonneg (fun x => mul_nonneg (hb x).1
    (Set.indicator_nonneg (fun y _ => sub_nonneg.mpr (hb y).2) (x+z)))
  have he (z : ℝ) : 0 ≤ evenLag f z ∧ evenLag f z ≤ t := by
    unfold evenLag; constructor <;> linarith [hnon z,hnon (-z),hmax z,hmax (-z)]
  have avg (F : ℝ → ℝ) (H : ∀ z, 0 ≤ F z ∧ F z ≤ t) :
      0 ≤ (∫ z, F z ∂phaseMeasure) ∧ (∫ z, F z ∂phaseMeasure) ≤ t :=
    ⟨integral_nonneg (fun z => (H z).1), (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => (H z).1) (integrable_const t)
      (Filter.Eventually.of_forall fun z => (H z).2)).trans_eq (by simp)⟩
  constructor
  · intro j; have H := avg (phaseMean (evenLag f) d j) (fun u => avg _ (fun v => he (d*(j+u-v))))
    exact ⟨div_nonneg H.1 ht.le,(div_le_one ht).mpr H.2⟩
  · intro m hr; unfold normalizedLag; rw [eval_div]
    exact div_nonneg (m.physical hf hs hb hmass d hd 455 hr) ht.le

namespace R2

def goodPrice (r : Strip) : Prop := ∀ x : ℕ → ℝ, lagDomain x →
  (r.lo:ℝ) ≤ centerValue x/576 → centerValue x/576 ≤ r.hi →
  (cost:ℝ) + eval (baseTerms base.toList) x ≤ (scale:ℝ)*r.bound

theorem goodPrice_of_check (r : Strip) (l u : ℕ) (branch : ℤ) (ms : List Move)
    (hc : ms.all (Move.inRange 455) = true ∧ Packed.sizeBound base l u ms < Packed.bias ∧
      (Packed.checkedBound base cost l u branch ms : ℚ) = scale*r.bound)
    (hbranch : (branch:ℚ) = 576*((u:ℚ)*r.hi-(l:ℚ)*r.lo)) : goodPrice r := by
  intro x hx hlo hhi
  have H := program_upper cost branch hc.1 (by decide +kernel : 455 < base.size) (by decide +kernel)
    hc.2.1 x hx.1 (fun m h => hx.2 m (List.all_eq_true.mp hc.1 m h))
  have Eq : (Packed.checkedBound base cost l u branch ms : ℝ) = (scale:ℝ)*r.bound := by exact_mod_cast hc.2.2
  have B : (branch:ℝ) = 576*((u:ℝ)*r.hi-(l:ℝ)*r.lo) := by exact_mod_cast hbranch
  rw [Eq,B] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) u)]

end R2
end MinimumOverlap.Certificate.Dual
