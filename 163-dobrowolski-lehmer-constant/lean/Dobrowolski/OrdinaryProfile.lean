import Dobrowolski.IntegralFactors
import Dobrowolski.BlockAssembly

namespace Dobrowolski

open Finset Matrix Polynomial Real OrbitDescent

/-- Enumerate each label as often as its derivative multiplicity requires. -/
theorem multiplicity_schedule {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    ∃ l : Fin (∑ i, m i) → ι, ∀ i, (univ.filter (fun k => l k=i)).card=m i := by
  classical
  let Ω := Σ i : ι, Fin (m i)
  let e : Fin (∑ i, m i) ≃ Ω := Fintype.equivOfCardEq (by simp [Ω,Fintype.card_sigma])
  refine ⟨fun k => (e k).1,fun i => ?_⟩
  have he := e.sum_comp (fun j : Ω => if j.1=i then (1:ℕ) else 0)
  calc _ = ∑ k, if (e k).1=i then (1:ℕ) else 0 := (Finset.sum_boole (R := ℕ) _ _).symm
       _ = ∑ j : Ω, if j.1=i then (1:ℕ) else 0 := he
       _ = _ := by
         change (∑ j : (Σ u : ι, Fin (m u)), if j.1=i then (1:ℕ) else 0) = m i
         rw [Fintype.sum_sigma,Finset.sum_eq_single i]
         · simp
         · intro j _ hj
           simp [hj]
         · simp

private theorem gram_le_coarse {N r : ℕ} (hr : r ≤ N) : gramAtOne N r ≤ (N:ℝ)^(r^2) := by
  have hc (j : ℕ) : 1 ≤ gramCost j := by
    have hh := Nat.factorial_le (show j ≤ 2*j by omega)
    have h : (1:ℝ) ≤ ((2*j).factorial:ℝ)/j.factorial :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hh)
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ 2*(j:ℝ)+1) (one_le_pow₀ h)
  exact (gramAtOne_le hr).trans (div_le_self (by positivity) (one_le_prod₀ fun j _ => hc j))

noncomputable def powerFactor (z : K) (a b : ℕ) : ℝ :=
  if a=b then ‖(overComplex (minpoly ℤ (z^a))).discr‖ else
    ‖(overComplex (minpoly ℤ (z^a))).resultant (overComplex (minpoly ℤ (z^b)))‖

theorem powerFactor_ge_one {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 1 ≤ powerFactor z a b := by
  unfold powerFactor
  split_ifs with h
  · exact power_discr_ge_one hi hs ha
  · exact power_resultant_ge_one hi hs ha hb h

theorem log_conjugates {z : K} (hi : IsIntegral ℤ z) :
    ∑ u : conjugates z, log (max 1 ‖(u.val:ℂ)‖) = log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  have h : mahlerMeasure (minpoly ℤ z) = ∏ u : conjugates z, max 1 ‖(u.val:ℂ)‖ := by
    rw [mahlerMeasure,(minpoly.monic hi).leadingCoeff]
    simp only [Int.cast_one,abs_one,one_mul]
    change (((minpoly ℤ z).aroots ℂ).map _).prod = _
    rw [complex_roots hi,Multiset.map_map]
    change (∏ u ∈ conjugates z, max 1 ‖(u:ℂ)‖) = _
    exact prod_subtype _ (fun _ => Iff.rfl) _
  rw [h,Real.log_prod]
  exact fun _ _ => (zero_lt_one.trans_le (le_max_left ..)).ne'

/-- The ordinary determinant inequality for every finite prime or
nonprime profile. All terms here refer to actual powered polynomials. -/
theorem ordinary_profile {z : K} (hi : IsIntegral ℤ z) (hz : z ≠ 0)
    (hs : PowerSeparated (minpoly ℤ z)) (ns : Finset ℕ) (hn : ∀ i ∈ ns, 0 < i)
    (m : ↥ns → ℕ) (hm : 0 < ∑ i, m i) :
    let d := (minpoly ℤ z).natDegree
    let N := d*(∑ i, m i)
    (∑ i : ns, ∑ j : ns, (m i*m j:ℕ)*log (powerFactor z i j)) ≤
      d*(∑ i : ns, (m i:ℝ)^2)*log N +
        2*N*(∑ i : ns, (m i:ℝ)*i.val)*log (mahlerMeasure (minpoly ℤ z)) := by
  classical
  let U := ↥(conjugates z)
  let Q := ↥ns × U
  let d := (minpoly ℤ z).natDegree
  let N := ∑ q : Q, m q.1
  let node (q : Q) := powerNode z q.1 q.2
  have hu : Fintype.card U = d := by rw [Fintype.card_coe]; exact conjugates_card z hi
  have hd : 0 < d := minpoly.natDegree_pos hi
  have hN : N = d*(∑ i, m i) := by
    simp [N,Q,Fintype.sum_prod_type,hu,Finset.mul_sum]
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN ▸ Nat.mul_pos hd hm
  obtain ⟨l,hl⟩ := multiplicity_schedule (fun q : Q => m q.1)
  have he (q : Q) : node q ≠ 0 := by
    obtain ⟨σ,hσ⟩ := (mem_conjugates.mp q.2.prop).exists_algEquiv
    have hh : q.2.val ≠ 0 := hσ ▸ (_root_.map_ne_zero σ).mpr hz
    exact pow_ne_zero _ ((_root_.map_ne_zero (algebraMap K ℂ)).mpr hh)
  have hlower := powerOrbit_determinant hi hs ns hn m l hl
  have hupper := confluent_ordinary_upper l node (powerOrbit_injective hi hs ns hn) he (fun q => m q.1) hl
  let V := confluentMatrix (node ∘ l)
  have hpair : ‖V.det‖^2 = ∏ i : ns, ∏ j : ns, (powerFactor z i j)^(m i*m j) := by
    apply hlower.trans
    congr 1 with i
    congr 1 with j
    simp only [powerFactor,Subtype.ext_iff]
  have hnode : ‖V.det‖^2 ≤ ∏ q : Q, max 1 ‖node q‖^(2*m q.1*N) * (N:ℝ)^(m q.1^2) := by
    apply hupper.trans
    apply prod_le_prod₀
    · intro q _
      apply mul_nonneg (by positivity)
      rw [gramAtOne_choose (single_le_sum (f := fun q : Q => m q.1) (fun _ _ => Nat.zero_le _) (mem_univ q))]
      exact prod_nonneg fun _ _ => by positivity
    · intro q _
      have hmq : m q.1 ≤ N := single_le_sum (f := fun q : Q => m q.1) (fun _ _ => Nat.zero_le _) (mem_univ q)
      have hg := gram_le_coarse hmq
      have hgr : 0 ≤ gramAtOne N (m q.1) := by rw [gramAtOne_choose hmq]; exact prod_nonneg fun _ _ => by positivity
      exact mul_le_mul (pow_le_pow_right₀ (le_max_left ..) (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
        hg hgr (by positivity)
  have hp (i j : ↥ns) : 0 < powerFactor z i j := zero_lt_one.trans_le (powerFactor_ge_one hi hs (hn _ i.prop) (hn _ j.prop))
  rw [hpair] at hnode
  have hg := log_le_log (prod_pos (fun i _ => prod_pos (fun j _ => pow_pos (hp i j) _))) hnode
  rw [Real.log_prod (fun i _ => (prod_pos (fun j _ => pow_pos (hp i j) _)).ne'),
    Real.log_prod (fun q _ => mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left ..)).ne') (pow_ne_zero _ hNpos.ne'))] at hg
  simp_rw [Real.log_prod (fun j _ => (pow_pos (hp _ j) _).ne'),log_pow] at hg
  have hlog (q : Q) : log (max 1 ‖node q‖) = (q.1.val:ℝ)*log (max 1 ‖(q.2.val:ℂ)‖) := by
    dsimp [node,powerNode]
    rw [norm_pow,← log_pow]
    by_cases h : ‖(q.2.val:ℂ)‖ ≤ 1
    · simp [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
    · simp [max_eq_right (le_of_not_ge h),max_eq_right (one_le_pow₀ (le_of_not_ge h))]
  have hlq (q : Q) : log (max 1 ‖node q‖^(2*m q.1*N) * (N:ℝ)^(m q.1^2)) =
      (2*(N:ℝ))*((m q.1:ℝ)*q.1.val)*log (max 1 ‖(q.2.val:ℂ)‖) + (m q.1:ℝ)^2*log N := by
    rw [log_mul (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left ..)).ne') (pow_ne_zero _ hNpos.ne'),log_pow,log_pow,hlog]
    push_cast; ring
  simp_rw [hlq] at hg
  have htot : (∑ q : Q, (2*(N:ℝ)*((m q.1:ℝ)*q.1.val)*log (max 1 ‖(q.2.val:ℂ)‖) + (m q.1:ℝ)^2*log N)) =
      d*(∑ i : ns, (m i:ℝ)^2)*log N + 2*N*(∑ i : ns, (m i:ℝ)*i.val)*log (mahlerMeasure (minpoly ℤ z)) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,hu,
      ← sum_mul]
    have hM : (∑ u : U, log (max 1 ‖(u.val:ℂ)‖)) = _ := log_conjugates hi
    rw [hM]
    ring
  rw [htot,hN] at hg
  exact hg

end Dobrowolski
