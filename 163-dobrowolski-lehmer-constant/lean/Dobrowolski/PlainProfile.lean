import Dobrowolski.ProfileBound
import Dobrowolski.OrdinaryPacking

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent TraceOrbit IntermediateField PairLayout

local instance (t : K) : NumberField ℚ⟮t⟯ where
  to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) t)

/-- The ordinary Blichfeldt floor applies to the actual powered minimal polynomial. -/
theorem ordinary_powered_floor {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) {n : ℕ} (hn : 0 < n) :
    let d : ℝ := (minpoly ℤ z).natDegree
    d*(1+log π)-(2+3*log d) ≤ log (powerFactor z n n) := by
  let F := ℚ⟮z^n⟯
  have hdim : Module.finrank ℚ F = (minpoly ℤ z).natDegree := by
    change Module.finrank ℚ ℚ⟮z^n⟯ = _
    rw [adjoin.finrank ((hi.pow n).tower_top (A := ℚ)),minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hi.pow n),
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),powered_degree hi hs hn]
  have hF := TraceLattice.ordinary_field_floor F (hdim.symm ▸ hd)
  dsimp only at hF
  rw [hdim] at hF
  have hp : 0 < |(NumberField.discr F:ℝ)| := abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  exact hF.trans (by simpa only [powerFactor,ite_true,overComplex] using log_le_log hp (simple_field_floor (hi.pow n)))

/-- The determinant estimate with all the individual Gram denominators,
all the distinct prime resultants, and a common discriminant floor. -/
theorem ordinary_profile_bound {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (h1 : 1 ∈ ns) (hp : ∀ i ∈ ns, i ≠ 1 → i.Prime) (m : ↥ns → ℕ)
    (hm : 0 < m ⟨1,h1⟩) (δ : ℝ)
    (hd : ∀ i : ns, (minpoly ℤ z).natDegree*δ ≤ log (powerFactor z i.val i.val)) :
    let d : ℝ := (minpoly ℤ z).natDegree
    let S : ℝ := ∑ i : ns, (m i:ℝ)
    let H : ℝ := ∑ i : ns, (m i:ℝ)*i.val
    let Q := ∑ i : ns, (m i:ℝ)^2
    let r := m ⟨1,h1⟩
    let J := ∑ i : ns, log (gramJ (m i))
    (2*r*(∑ i : ns, (m i:ℝ)*log i.val)+J+Q*(δ-log d-log S)) /
      (2*S*H) ≤ log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  let U := ↥(conjugates z)
  let α := ↥ns × U
  let d := (minpoly ℤ z).natDegree
  let s := ∑ i : ns, m i
  let S : ℝ := ∑ i : ns, (m i:ℝ)
  let H : ℝ := ∑ i : ns, (m i:ℝ)*i.val
  let Q := ∑ i : ns, (m i:ℝ)^2
  let r := m ⟨1,h1⟩
  let J := ∑ i : ns, log (gramJ (m i))
  let G := ∑ i : ns, (m i:ℝ)*log i.val
  let L := log (mahlerMeasure (minpoly ℤ z))
  have hs' : 0 < s := hm.trans_le (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ (⟨1,h1⟩ : ↥ns)))
  have hsS : (s:ℝ)=S := by simp [S,s]
  have hS : 0<S := hsS ▸ (by exact_mod_cast hs' : 0 < (s:ℝ))
  have hH : 0<H := by
    have H₀ := single_le_sum (s := (univ : Finset ↥ns)) (f := fun i : ns => (m i:ℝ)*i.val)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mem_univ (⟨1,h1⟩ : ↥ns))
    have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hm
    change (r:ℝ)*(1:ℕ) ≤ H at H₀
    exact hr₀.trans_le (by simpa using H₀)
  let p : Pairing α := ⟨id,fun _ => rfl,fun _ => False,fun _ => isFalse id,fun _ h => h.elim⟩
  let : IsEmpty p.Exterior := ⟨fun a => a.prop⟩
  have hcard : Fintype.card U=d := by rw [Fintype.card_coe]; exact conjugates_card z hi
  have hN : ∑ u : α, m u.1 = d*s := by simp [α,Fintype.sum_prod_type,hcard,s,mul_sum]
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast minpoly.natDegree_pos hi
  have hn (i : ℕ) (h : i ∈ ns) : 0 < i := by
    by_cases h' : i=1
    · omega
    · exact (hp _ h h').pos
  have hnz (u : α) : powerNode z u.1 u.2 ≠ 0 := by
    have hh := (mem_conjugates.mp u.2.prop).symm.ne_zero hz
    exact pow_ne_zero _ ((_root_.map_ne_zero (algebraMap K ℂ)).mpr hh)
  have he := paired_profile hi hs ns hn m p (fun _ _ => rfl)
    (hN ▸ Nat.mul_pos (minpoly.natDegree_pos hi) hs') hnz (fun u => isEmptyElim u)
  dsimp only at he
  rw [hN,sum_ordinary_logCost hi] at he
  have hext : (∑ u : p.Exterior, pairLogCost (d*s) (m u.val.1) (powerNode z u.val.1 u.val.2)) = 0 := sum_of_isEmpty _
  rw [hext,add_zero] at he
  have h := (prime_contribution hi hs ns h1 hp m δ hd).trans he
  have hJ : (∑ i : ns, ((m i:ℝ)^2*log ((d*s:ℕ):ℝ)-log (gramJ (m i)))) = Q*log ((d*s:ℕ):ℝ)-J := by
    rw [sum_sub_distrib,← sum_mul]
  change d*(2*(r:ℝ)*G+Q*δ) ≤ d*(∑ i : ns, ((m i:ℝ)^2*log ((d*s:ℕ):ℝ)-log (gramJ (m i))))+
    2*((d*s:ℕ):ℝ)*H*L at h
  rw [hJ,Nat.cast_mul,hsS,log_mul hdpos.ne' hS.ne'] at h
  apply (div_le_iff₀ (by positivity : 0 < 2*S*H)).mpr
  apply (mul_le_mul_iff_right₀ hdpos).mp
  change d*(2*(r:ℝ)*G+J+Q*(δ-log d-log S)) ≤ d*(L*(2*S*H))
  linarith only [h]

end Dobrowolski
