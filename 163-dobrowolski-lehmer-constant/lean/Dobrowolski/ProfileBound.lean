import Dobrowolski.OrbitProfile
import Dobrowolski.PrimeContribution

namespace Dobrowolski

open Finset Polynomial Real OrbitDescent

private theorem normalize_pair_cost {d S L r k : ℝ} (hd : 0<d) (hS : 0<S) (hL : 0<L)
    (hr : 0<r) (hk : 0≤k) (J J₂ : ℝ) :
    let f := 2*k/d
    let C := exp ((J₂-2*J)/(2*r^2))
    k*(2*r^2*(log (2*L/k)+log (d*S))+2*J-J₂) = -d*r^2*f*log (f*C/(4*L*S)) := by
  rcases hk.eq_or_lt with h | h
  · subst k; simp
  have H : (2*k/d)*exp ((J₂-2*J)/(2*r^2))/(4*L*S) =
      exp ((J₂-2*J)/(2*r^2))/((2*L/k)*(d*S)) := by field_simp; ring
  dsimp only
  rw [H,log_div (exp_pos _).ne' (by positivity),log_exp,log_mul (x := 2*L/k) (y := d*S) (by positivity) (by positivity)]
  field_simp
  ring

/-- Equation (1) with prime-only exponents, after dropping both finite
degree corrections. The input is a uniform signature-dependent lower
bound for all the powered discriminants. -/
theorem effective_profile {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0) (hr : IsConjRoot ℚ z⁻¹ z)
    (hs : PowerSeparated (minpoly ℤ z)) (ns : Finset ℕ) (h1 : 1 ∈ ns)
    (hp : ∀ i ∈ ns, i ≠ 1 → i.Prime) (m : ↥ns → ℕ) (hm : 0 < m ⟨1,h1⟩)
    (hL : 0 < log (mahlerMeasure (minpoly ℤ z))) (δ h : ℝ)
    (hdisc : ∀ i : ns, (minpoly ℤ z).natDegree *
      (δ-h*(2*(exterior z).card/(minpoly ℤ z).natDegree : ℝ)) ≤ log (powerFactor z i.val i.val)) :
    let d : ℝ := (minpoly ℤ z).natDegree
    let S : ℝ := ∑ i : ns, (m i:ℝ)
    let H : ℝ := ∑ i : ns, (m i:ℝ)*i.val
    let Q := ∑ i : ns, (m i:ℝ)^2
    let r := m ⟨1,h1⟩
    let J := ∑ i : ns, log (gramJ (m i))
    let C := exp ((log (gramJ (r+r))-2*log (gramJ r))/(2*(r:ℝ)^2))
    (2*r*(∑ i : ns, (m i:ℝ)*log i.val)+J+Q*(δ-log d-log S)) /
      (2*S*H+4*S*(r:ℝ)^2/C*exp (h*Q/(r:ℝ)^2-1)) ≤ log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  let d : ℝ := (minpoly ℤ z).natDegree
  let s := ∑ i : ns, m i
  let S : ℝ := ∑ i : ns, (m i:ℝ)
  let H : ℝ := ∑ i : ns, (m i:ℝ)*i.val
  let Q := ∑ i : ns, (m i:ℝ)^2
  let r := m ⟨1,h1⟩
  let J := ∑ i : ns, log (gramJ (m i))
  let C := exp ((log (gramJ (r+r))-2*log (gramJ r))/(2*(r:ℝ)^2))
  let G := ∑ i : ns, (m i:ℝ)*log i.val
  let k := (exterior z).card
  let f := 2*(k:ℝ)/d
  let L := log (mahlerMeasure (minpoly ℤ z))
  have hd : 0 < d := by dsimp [d]; exact_mod_cast minpoly.natDegree_pos hi
  have hs' : 0 < s := hm.trans_le (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ (⟨1,h1⟩ : ↥ns)))
  have hsS : (s:ℝ) = S := by simp [S,s]
  have hS : 0 < S := hsS ▸ (by exact_mod_cast hs' : 0 < (s:ℝ))
  have hn (i : ℕ) (hi : i ∈ ns) : 0 < i := by
    by_cases h : i=1
    · omega
    · exact (hp _ hi h).pos
  have hH : 0 < H := by
    have H₀ := single_le_sum (s := (univ : Finset ↥ns)) (f := fun i : ns => (m i:ℝ)*i.val)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mem_univ (⟨1,h1⟩ : ↥ns))
    have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hm
    change (r:ℝ)*(1:ℕ) ≤ H at H₀
    simpa only [Nat.cast_one,mul_one] using hr₀.trans_le (by simpa using H₀)
  have hC : 0 < C := exp_pos _
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hm
  have hf : 0 ≤ f := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd.le
  have hlow := prime_contribution hi hs ns h1 hp m (δ-h*f) hdisc
  have hdet := orbit_pair_profile hi hz hr hs ns hn h1 m hs'
  dsimp only at hlow hdet
  have hh := hlow.trans hdet
  let N := (minpoly ℤ z).natDegree*s
  have hN : (N:ℝ) = d*S := by change ((_ * s:ℕ):ℝ)=_; rw [Nat.cast_mul,hsS]
  have hJ : (∑ i : ns, ((m i:ℝ)^2*log N-log (gramJ (m i)))) = Q*log N-J := by
    rw [sum_sub_distrib,← sum_mul]
  change d*(2*(r:ℝ)*G+Q*(δ-h*f)) ≤ d*(∑ i : ns, ((m i:ℝ)^2*log N-log (gramJ (m i))))+
    2*(N:ℝ)*H*L+k*(2*(r:ℝ)^2*(log (2*L/k)+log N)+2*log (gramJ r)-log (gramJ (r+r))) at hh
  rw [hJ,hN,normalize_pair_cost hd hS hL hr₀ (Nat.cast_nonneg k),log_mul hd.ne' hS.ne'] at hh
  change _ ≤ d*(Q*(log d+log S)-J)+2*(d*S)*H*L+ -d*(r:ℝ)^2*f*log (f*C/(4*L*S)) at hh
  apply eliminate_off_circle_fraction (hD := (by positivity : 0 < 2*S*H)) (hL := hL) (hS := hS)
    (hr := hr₀) (hC := hC) (hf := hf)
  apply (mul_le_mul_iff_right₀ hd).mp
  change d*((2*(r:ℝ)*G+J+Q*(δ-log d-log S))+(r:ℝ)^2*f*log (f*C/(4*L*S))-h*Q*f) ≤ d*(2*S*H*L)
  linarith only [hh]

end Dobrowolski
