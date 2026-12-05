import Dobrowolski.PoweredFactors

namespace Dobrowolski

open OrbitDescent TraceOrbit Polynomial Finset

noncomputable abbrev overComplex (P : ℤ[X]) := P.map (Int.castRingHom ℂ)

theorem resultant_norm_int (P Q : ℤ[X]) :
    ‖(overComplex P).resultant (overComplex Q)‖ = |((P.resultant Q:ℤ):ℝ)| := by
  unfold overComplex
  rw [natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int,
    natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int,resultant_map_map]
  exact Complex.norm_intCast _

theorem discr_norm_int (P : ℤ[X]) (hm : P.Monic) :
    ‖(overComplex P).discr‖ = |(P.discr:ℝ)| := by
  by_cases hd : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd]
    rw [overComplex,Polynomial.map_C,discr_C,discr_C]; norm_num
  let f := Int.castRingHom ℂ
  have he : (overComplex P).natDegree = P.natDegree := natDegree_map_eq_of_injective f.injective_int P
  have hi := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  have hc := resultant_deriv (f := overComplex P)
    (natDegree_pos_iff_degree_pos.mp (he ▸ Nat.pos_of_ne_zero hd))
  have hlc : (overComplex P).leadingCoeff = 1 := (hm.map f).leadingCoeff
  simp only [he,hlc,mul_one] at hc
  change (P.map f).resultant (P.map f).derivative _ _ = _ at hc
  rw [derivative_map,resultant_map_map,hi,hm.leadingCoeff,mul_one] at hc
  have hnorm := congrArg norm hc
  simp only [map_mul,map_pow,map_neg,map_one,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul] at hnorm
  exact hnorm.symm.trans (Complex.norm_intCast _)

private theorem abs_cast_ge_one {a : ℤ} (ha : |(a:ℝ)| ≠ 0) : 1 ≤ |(a:ℝ)| := by
  have h : a ≠ 0 := fun h => ha (by simp [h])
  exact_mod_cast Int.one_le_abs h

private theorem nodes_injective {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) : Function.Injective (powerNode z n) := by
  intro u v he
  let ns : Finset ℕ := {n}
  let a : ns := ⟨n,by simp [ns]⟩
  have h := powerOrbit_injective hi hs ns (by simpa [ns] using hn) (a₁ := (a,u)) (a₂ := (a,v)) he
  exact congrArg Prod.snd h

theorem power_discr_ge_one {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) :
    1 ≤ ‖(overComplex (minpoly ℤ (z^n))).discr‖ := by
  let F := minpoly ℤ (z^n)
  have he := discr_norm_int F (minpoly.monic (hi.pow n))
  apply (show ∀ x : ℝ, x = |(F.discr:ℝ)| → x ≠ 0 → 1 ≤ x by
    rintro _ rfl h; exact abs_cast_ge_one h) _ he
  rw [show overComplex F = rootProduct univ (powerNode z n) from powerOrbit_polynomial hi hs hn,
    rootProduct_discriminant]
  apply prod_ne_zero_iff.mpr
  intro u _
  apply prod_ne_zero_iff.mpr
  intro v _
  split_ifs with h
  · exact one_ne_zero
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((nodes_injective hi hs hn).ne h))

private theorem power_res_ne_zero {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ‖(overComplex (minpoly ℤ (z^a))).resultant (overComplex (minpoly ℤ (z^b)))‖ ≠ 0 := by
  rw [show overComplex (minpoly ℤ (z^a)) = rootProduct univ (powerNode z a) from powerOrbit_polynomial hi hs ha,
    show overComplex (minpoly ℤ (z^b)) = rootProduct univ (powerNode z b) from powerOrbit_polynomial hi hs hb,
    rootProduct_resultant]
  apply prod_ne_zero_iff.mpr
  intro u _
  apply prod_ne_zero_iff.mpr
  intro v _
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  let ns : Finset ℕ := {a,b}
  let i : ns := ⟨a,by simp [ns]⟩
  let j : ns := ⟨b,by simp [ns]⟩
  have hn : ∀ n ∈ ns, 0 < n := by simp [ns,ha,hb]
  have hij := powerOrbit_injective hi hs ns hn (a₁ := (i,u)) (a₂ := (j,v)) he
  exact hab (congrArg (fun q : ns × ↥(conjugates z) => q.1.val) hij)

theorem power_resultant_ge_one {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    1 ≤ ‖(overComplex (minpoly ℤ (z^a))).resultant (overComplex (minpoly ℤ (z^b)))‖ := by
  have h := power_res_ne_zero hi hs ha hb hab
  rw [resultant_norm_int] at h ⊢
  exact abs_cast_ge_one h

theorem power_resultant_prime_lower {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {p : ℕ} (hp : p.Prime) :
    (p:ℝ)^(minpoly ℤ z).natDegree ≤ ‖(overComplex (minpoly ℤ z)).resultant (overComplex (minpoly ℤ (z^p)))‖ := by
  have hn (a : K) (ha : a=z^1) : |(((minpoly ℤ a).resultant (minpoly ℤ (z^p)):ℤ):ℝ)| ≠ 0 := by
    subst a
    rw [← resultant_norm_int]
    exact power_res_ne_zero hi hs (by decide : 0 < 1) hp.pos hp.ne_one.symm
  have h := hn z (pow_one z).symm
  rw [resultant_norm_int]
  obtain ⟨w,hw⟩ := prime_pow_dvd_powered_resultant hi hs hp
  have hw' : w ≠ 0 := by intro h₀; simp [hw,h₀] at h
  rw [hw]
  push_cast
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^(minpoly ℤ z).natDegree)]
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast Int.one_le_abs hw'

end Dobrowolski
