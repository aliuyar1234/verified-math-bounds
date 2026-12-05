import Dobrowolski.PairedProfile
import Dobrowolski.ExteriorPairs

namespace Dobrowolski

open Finset Matrix Polynomial Real OrbitDescent PairLayout
open scoped ComplexConjugate

noncomputable def rootPairing (z : K) (hr : IsConjRoot ℚ z⁻¹ z) (ns : Finset ℕ) :
    Pairing (↥ns × ↥(conjugates z)) where
  flip u := (u.1,⟨reflected u.2.val,reflected_mem hr u.2.prop⟩)
  twice u := Prod.ext rfl (Subtype.ext (reflected_twice _))
  outside u := u.1.val=1 ∧ 1 < ‖(u.2.val:ℂ)‖
  test := Classical.decPred _
  apart u hu hv := by
    have hh := hv.2
    change 1 < ‖(reflected u.2.val:ℂ)‖ at hh
    rw [reflected_coe,norm_inv,Complex.norm_conj] at hh
    exact (inv_lt_one_of_one_lt₀ hu.2).asymm hh

private noncomputable def exteriorEquiv (z : K) (hr : IsConjRoot ℚ z⁻¹ z) (ns : Finset ℕ) (h1 : 1 ∈ ns) :
    (rootPairing z hr ns).Exterior ≃ ↥(exterior z) where
  toFun u := ⟨u.val.2.val,mem_filter.mpr ⟨u.val.2.prop,u.prop.2⟩⟩
  invFun v := ⟨(⟨1,h1⟩,⟨v.val,(mem_filter.mp v.prop).1⟩),rfl,(mem_filter.mp v.prop).2⟩
  left_inv u := Subtype.ext (Prod.ext (Subtype.ext u.prop.1.symm) rfl)
  right_inv _ := rfl

private theorem log_max_pow (z : ℂ) (n : ℕ) : log (max 1 ‖z^n‖) = n*log (max 1 ‖z‖) := by
  rw [norm_pow,← log_pow]
  by_cases h : ‖z‖ ≤ 1
  · simp [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
  · simp [max_eq_right (le_of_not_ge h),max_eq_right (one_le_pow₀ (le_of_not_ge h))]

theorem sum_ordinary_logCost {z : K} (hi : IsIntegral ℤ z) (ns : Finset ℕ) (m : ↥ns → ℕ) (N : ℕ) :
    (∑ u : ↥ns × ↥(conjugates z), ordinaryLogCost N (m u.1) (powerNode z u.1 u.2)) =
      (minpoly ℤ z).natDegree*(∑ i : ns, ((m i:ℝ)^2*log N-log (gramJ (m i))))+
        2*N*(∑ i : ns, (m i:ℝ)*i.val)*log (mahlerMeasure (minpoly ℤ z)) := by
  let d := (minpoly ℤ z).natDegree
  let L := log (mahlerMeasure (minpoly ℤ z))
  let U := ↥(conjugates z)
  let α := ↥ns × U
  have hcard : Fintype.card U=d := by rw [Fintype.card_coe]; exact conjugates_card z hi
  change (∑ u : α, ordinaryLogCost N (m u.1) (powerNode z u.1 u.2)) =
      d*(∑ i : ns, ((m i:ℝ)^2*log N-log (gramJ (m i))))+2*N*(∑ i : ns, (m i:ℝ)*i.val)*L
  have hs' (u : α) : ordinaryLogCost N (m u.1) (powerNode z u.1 u.2) =
      2*N*((m u.1:ℝ)*u.1.val)*log (max 1 ‖(u.2.val:ℂ)‖) +
      ((m u.1:ℝ)^2*log N-log (gramJ (m u.1))) := by
    dsimp [ordinaryLogCost,powerNode]
    rw [log_max_pow]
    ring
  simp_rw [hs']
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,hcard,← sum_mul]
  have hM : (∑ u : U, log (max 1 ‖(u.val:ℂ)‖)) = L := log_conjugates hi
  rw [hM]
  ring

/-- The arithmetic determinant for the reciprocal orbit, including the
Gram factors and the total correction from all exterior-interior pairs.
Both radial errors of order one over the degree have been discarded. -/
theorem orbit_pair_profile {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0) (hr : IsConjRoot ℚ z⁻¹ z)
    (hs : PowerSeparated (minpoly ℤ z)) (ns : Finset ℕ) (hn : ∀ i ∈ ns, 0 < i) (h1 : 1 ∈ ns)
    (m : ↥ns → ℕ) (hm : 0 < ∑ i : ns, m i) :
    let d := (minpoly ℤ z).natDegree
    let N := d*∑ i : ns, m i
    let L := log (mahlerMeasure (minpoly ℤ z))
    let r := m ⟨1,h1⟩
    let k := (exterior z).card
    (∑ i : ns, ∑ j : ns, ((m i*m j:ℕ):ℝ)*log (powerFactor z i j)) ≤
      d*(∑ i : ns, ((m i:ℝ)^2*log N-log (gramJ (m i)))) + 2*N*(∑ i : ns, (m i:ℝ)*i.val)*L +
      k*(2*(r:ℝ)^2*(log (2*L/k)+log N)+2*log (gramJ r)-log (gramJ (r+r))) := by
  classical
  let d := (minpoly ℤ z).natDegree
  let N := d*∑ i : ns, m i
  let L := log (mahlerMeasure (minpoly ℤ z))
  let r := m ⟨1,h1⟩
  let k := (exterior z).card
  let U := ↥(conjugates z)
  let α := ↥ns × U
  let p := rootPairing z hr ns
  have hd : 0 < d := minpoly.natDegree_pos hi
  have hcard : Fintype.card U=d := by rw [Fintype.card_coe]; exact conjugates_card z hi
  have hN : ∑ q : α, m q.1 = N := by simp [N,α,Fintype.sum_prod_type,hcard,mul_sum]
  have hN₀ : 0 < ∑ q : α, m q.1 := hN ▸ Nat.mul_pos hd hm
  have hnz (u : α) : powerNode z u.1 u.2 ≠ 0 := by
    have hh := (mem_conjugates.mp u.2.prop).symm.ne_zero hz
    exact pow_ne_zero _ ((_root_.map_ne_zero (algebraMap K ℂ)).mpr hh)
  have he (u : p.Exterior) : 1 < ‖powerNode z u.val.1 u.val.2‖ ∧
      powerNode z (p.flip u.val).1 (p.flip u.val).2 = (conj (powerNode z u.val.1 u.val.2))⁻¹ := by
    change 1 < ‖(u.val.2.val:ℂ)^u.val.1.val‖ ∧
      (reflected u.val.2.val:ℂ)^u.val.1.val = (conj ((u.val.2.val:ℂ)^u.val.1.val))⁻¹
    rw [u.prop.1,pow_one,pow_one]
    exact ⟨u.prop.2,reflected_coe _⟩
  have H := paired_profile hi hs ns hn m p (fun _ _ => rfl) hN₀ hnz he
  dsimp only at H
  rw [hN] at H
  have hO := sum_ordinary_logCost hi ns m N
  let C := 2*(r:ℝ)^2*log N+2*log (gramJ r)-log (gramJ (r+r))
  let e := exteriorEquiv z hr ns h1
  have hpc (u : p.Exterior) : pairLogCost N (m u.val.1) (powerNode z u.val.1 u.val.2) =
      2*(r:ℝ)^2*log (2*log ‖((e u).val:ℂ)‖)+C := by
    have he' : u.val.1=⟨1,h1⟩ := Subtype.ext u.prop.1
    dsimp only [pairLogCost,powerNode]
    change _ = 2*(r:ℝ)^2*log (2*log ‖(u.val.2.val:ℂ)‖)+C
    rw [he']
    simp only [pow_one]
    dsimp [C,r]
    ring
  have hp := e.sum_comp (fun u : exterior z => 2*(r:ℝ)^2*log (2*log ‖(u.val:ℂ)‖)+C)
  have hsum : ∑ u ∈ exterior z, log (2*log ‖(u:ℂ)‖) ≤ k*log (2*L/k) := by
    rcases (exterior z).eq_empty_or_nonempty with h | h
    · simp [k,h]
    · exact exterior_log_mean hi h
  have hS : (∑ v : ↥(exterior z), log (2*log ‖(v.val:ℂ)‖)) ≤ k*log (2*L/k) := by
    rwa [← Finset.sum_subtype (exterior z) (fun _ => Iff.rfl) (fun u : K => log (2*log ‖(u:ℂ)‖))]
  rw [hO] at H
  simp_rw [hpc] at H
  rw [hp,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at H
  dsimp only
  change _ ≤ _+k*(2*(r:ℝ)^2*(log (2*L/k)+log N)+2*log (gramJ r)-log (gramJ (r+r)))
  change _ ≤ _+(2*(r:ℝ)^2*_ + k*C) at H
  dsimp only [C] at H
  linarith only [H,mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(r:ℝ)^2)]

end Dobrowolski
