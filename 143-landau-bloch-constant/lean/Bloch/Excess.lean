import Bloch.Passage
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory Filter
open scoped Interval

namespace Bloch

/-- Finite-path excess-length inequality. A separate set can be used for each
successful band crossing. Writing J as the integral of the weighted speed
minus radial velocity keeps the same J for all later budget stages. -/
theorem compact_excess_length {ι : Type*} (I : Finset ι) (seg : ι → Set ℝ)
    (gain : ι → ℝ) {a b : ℝ} (hab : a ≤ b) {r s v f L E : ℝ → ℝ}
    (hseg : ∀ i ∈ I, seg i ⊆ Ioc a b)
    (hmeas : ∀ i ∈ I, MeasurableSet (seg i))
    (hdis : (↑I : Set ι).PairwiseDisjoint seg)
    (hv : ∀ t ∈ Ioc a b, 0 ≤ v t)
    (hbase : ∀ t ∈ Ioc a b, L (r t) ≤ f t)
    (hr : ∀ t ∈ uIcc a b, HasDerivAt r (s t) t)
    (hE : ∀ t ∈ uIcc a b, HasDerivAt E (L (r t)) (r t))
    (hvi : IntervalIntegrable (fun t => (f t - L (r t))*v t) volume a b)
    (hsi : IntervalIntegrable (fun t => L (r t)*s t) volume a b)
    (hJi : IntervalIntegrable (fun t => L (r t)*(v t-s t)) volume a b)
    (hg : ∀ i ∈ I, gain i ≤ ∫ t in seg i, (f t-L (r t))*v t) :
    E (r b) - E (r a) + (∑ i ∈ I, gain i) + (∫ t in a..b, L (r t)*(v t-s t)) ≤
      ∫ t in a..b, f t*v t := by
  let V (t : ℝ) := (f t-L (r t))*v t
  have intV : IntegrableOn V (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hvi
  have hs : (⋃ i ∈ I, seg i) ⊆ Ioc a b := iUnion₂_subset hseg
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] V :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <| Eventually.of_forall fun t ht =>
      mul_nonneg (sub_nonneg.mpr (hbase t ht)) (hv t ht)
  have he : (∑ i ∈ I, gain i) ≤ ∫ t in a..b, V t := by
    rw [intervalIntegral.integral_of_le hab]
    exact (Finset.sum_le_sum hg).trans
      ((integral_biUnion_finset I hmeas hdis (fun i hi => intV.mono_set (hseg i hi))).symm.le.trans
        (setIntegral_mono_set intV hnn hs.eventuallyLE))
  have prim := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => (hE t ht).comp t (hr t ht)) hsi
  simp only [Function.comp_apply] at prim
  have decomp : (fun t => f t*v t) = fun t => (L (r t)*s t + V t) + L (r t)*(v t-s t) := by
    funext t
    dsimp [V]
    ring
  rw [decomp, intervalIntegral.integral_add (hsi.add hvi) hJi,
    intervalIntegral.integral_add hsi hvi, prim]
  linarith

end Bloch
