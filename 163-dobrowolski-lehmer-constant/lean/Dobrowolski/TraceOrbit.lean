import Dobrowolski.OrbitDescent
import Dobrowolski.Discriminant

namespace Dobrowolski.TraceOrbit

open Finset Polynomial OrbitDescent

noncomputable def traceValue (x : K) : K := x+x⁻¹

theorem orbit_image (f : K → K) (comm : ∀ (σ : K ≃ₐ[ℚ] K) x, σ (f x) = f (σ x))
    (z : K) : (conjugates z).image f = conjugates (f z) := by
  classical
  ext y
  rw [mem_image,mem_conjugates,isConjRoot_iff_exists_algEquiv]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
    exact ⟨σ,comm σ z⟩
  · rintro ⟨σ,rfl⟩
    exact ⟨σ z,mem_conjugates.mpr (isConjRoot_of_algEquiv' z σ),(comm σ z).symm⟩

private theorem image_trace (z : K) :
    (conjugates z).image traceValue = conjugates (traceValue z) :=
  orbit_image traceValue (fun σ x => by simp [traceValue]) z

private theorem inverse_in_orbit {z x : K} (hr : IsConjRoot ℚ z⁻¹ z) (hx : x ∈ conjugates z) :
    x⁻¹ ∈ conjugates z := by
  obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
  rw [← map_inv₀, mem_conjugates]
  exact (isConjRoot_of_algEquiv' _ σ).trans hr

private theorem orbit_nontorsion {z x : K} (hx : x ∈ conjugates z)
    (hz : z ≠ 0) (hn : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    x ≠ 0 ∧ ∀ n : ℕ, 0 < n → x^n ≠ 1 := by
  obtain ⟨σ,rfl⟩ := (mem_conjugates.mp hx).exists_algEquiv
  refine ⟨(_root_.map_ne_zero σ).mpr hz, ?_⟩
  intro n h he
  apply hn n h
  apply σ.injective
  simpa only [map_pow,map_one] using he

private theorem inverse_distinct {x : K} (hx : x ≠ 0) (hn : x^2 ≠ 1) : x ≠ x⁻¹ := by
  intro he
  exact hn (by rw [pow_two]; nth_rw 2 [he]; exact mul_inv_cancel₀ hx)

theorem trace_fiber {z x : K} (hr : IsConjRoot ℚ z⁻¹ z) (hx : x ∈ conjugates z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    (conjugates z).filter (fun y => traceValue y = traceValue x) = {x,x⁻¹} := by
  classical
  ext y
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hy,h⟩
    have hx' := (orbit_nontorsion hx hz hnt).1
    have hy' := (orbit_nontorsion hy hz hnt).1
    unfold traceValue at h
    field_simp at h
    have hh : (y-x)*(y*x-1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hh with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (by field_simp; exact sub_eq_zero.mp h2)
  · rintro (rfl | rfl)
    · exact ⟨hx,rfl⟩
    · exact ⟨inverse_in_orbit hr hx,by simp [traceValue,add_comm]⟩

theorem trace_integral {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z) :
    IsIntegral ℤ (traceValue z) := by
  obtain ⟨σ,hσ⟩ := hr.exists_algEquiv
  exact hi.add (hσ ▸ map_isIntegral_int σ hi)

theorem trace_degree {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    (minpoly ℤ z).natDegree = (minpoly ℤ (traceValue z)).natDegree*2 := by
  classical
  rw [← conjugates_card z hi,← conjugates_card _ (trace_integral hi hr),← image_trace]
  rw [card_eq_sum_card_image traceValue (conjugates z)]
  conv_rhs => rw [← Nat.nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  rw [trace_fiber hr hx hz hnt]
  obtain ⟨hn,ht⟩ := orbit_nontorsion hx hz hnt
  exact Finset.card_pair (inverse_distinct hn (ht 2 (by decide)))

/-- Each reciprocal pair of linear factors is the quadratic used in
the trace lift. -/
theorem polynomial_eq_traceLift {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    (minpoly ℤ z).map (Int.castRingHom ℂ) =
      traceLift ((minpoly ℤ (traceValue z)).map (Int.castRingHom ℂ)) := by
  classical
  let f := algebraMap K ℂ
  let lin (x : K) : ℂ[X] := X-C (f x)
  let quad (x : K) := traceQuadratic (f x)
  have he {v : K} (hv : IsIntegral ℤ v) : (minpoly ℤ v).map (Int.castRingHom ℂ) =
      ∏ x ∈ conjugates v, lin x := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic hv).map _)]
    change (((minpoly ℤ v).aroots ℂ).map _).prod = _
    rw [complex_roots hv,Multiset.map_map]
    rfl
  rw [he hi]
  unfold traceLift
  change _ = (((minpoly ℤ (traceValue z)).aroots ℂ).map traceQuadratic).prod
  rw [complex_roots (trace_integral hi hr),Multiset.map_map]
  change _ = ∏ v ∈ conjugates (traceValue z), quad v
  rw [← Finset.prod_fiberwise_of_maps_to
    (t := conjugates (traceValue z)) (g := traceValue)
    (fun x hx => image_trace z ▸ mem_image_of_mem _ hx) lin]
  apply Finset.prod_congr rfl
  intro v hv
  rw [← image_trace] at hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hn,ht⟩ := orbit_nontorsion hx hz hnt
  rw [trace_fiber hr hx hz hnt,Finset.prod_insert (by simpa using inverse_distinct hn (ht 2 (by decide))),
    Finset.prod_singleton]
  have hfx : f x ≠ 0 := (_root_.map_ne_zero f).mpr hn
  have hc : C (f x) * C ((f x)⁻¹) = (1:ℂ[X]) := by rw [← C_mul,mul_inv_cancel₀ hfx,C_1]
  simp only [lin,quad,traceValue, map_add,map_inv₀,traceQuadratic]
  linear_combination hc

/-- Separated powers preserve the degree of the integer minimal polynomial. -/
theorem powered_degree {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) :
    (minpoly ℤ z).natDegree = (minpoly ℤ (z^n)).natDegree := by
  classical
  have hmap := orbit_image (fun x => x^n) (fun σ x => map_pow σ x n) z
  have hinj : Set.InjOn (fun x : K => x^n) (conjugates z) := by
    intro x hx y hy he
    let f := algebraMap K ℂ
    have hm (v : K) (hv : v ∈ conjugates z) : f v ∈ (minpoly ℤ z).aroots ℂ := by
      rw [complex_roots hi]
      exact Multiset.mem_map.mpr ⟨v,hv,rfl⟩
    apply f.injective
    exact (hs _ (hm x hx) _ (hm y hy) n n hn hn (by simpa [f, ← map_pow] using congrArg f he)).1
  rw [← conjugates_card z hi,← conjugates_card _ (hi.pow _),← hmap,card_image_of_injOn hinj]

theorem reciprocal_power {z : K} (hr : IsConjRoot ℚ z⁻¹ z) (n : ℕ) :
    IsConjRoot ℚ (z^n)⁻¹ (z^n) := by
  obtain ⟨σ,hσ⟩ := hr.exists_algEquiv
  exact isConjRoot_iff_exists_algEquiv.mpr ⟨σ,by rw [map_pow,hσ,inv_pow]⟩

theorem powered_trace_degree {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) :
    (minpoly ℤ z).natDegree = (minpoly ℤ (traceValue (z^n))).natDegree*2 := by
  exact (powered_degree hi hs hn).trans (trace_degree (hi.pow _) (reciprocal_power hr n)
    (pow_ne_zero _ hz) (fun k hk he => hnt (n*k) (Nat.mul_pos hn hk) (by rwa [pow_mul])))

/-- The discriminant floor applies to the actual powered minimal polynomial. -/
theorem powered_discr_floor {z : K} (hi : IsIntegral ℤ z) (hr : IsConjRoot ℚ z⁻¹ z)
    (hz : z ≠ 0) (hnt : ∀ n : ℕ, 0 < n → z^n ≠ 1) (hs : PowerSeparated (minpoly ℤ z))
    (hd : 4 ≤ (minpoly ℤ z).natDegree) {n : ℕ} (hn : 0 < n) :
    ‖((minpoly ℤ (traceValue (z^n))).map (Int.castRingHom ℂ)).discr‖^2 ≤
      ‖((minpoly ℤ (z^n)).map (Int.castRingHom ℂ)).discr‖ := by
  have hr' := reciprocal_power hr n
  have hi' := trace_integral (hi.pow n) hr'
  have ht := powered_trace_degree hi hr hz hnt hs hn
  have hroot (a : ℤ) : (minpoly ℤ (traceValue (z^n))).eval a ≠ 0 :=
    (minpoly.irreducible hi').not_isRoot_of_natDegree_ne_one (by omega)
  rw [polynomial_eq_traceLift (hi.pow n) hr' (pow_ne_zero _ hz)
    (fun k hk he => hnt (n*k) (Nat.mul_pos hn hk) (by rwa [pow_mul]))]
  exact traceLift_discr_floor _ (minpoly.monic hi') (hroot 2) (hroot (-2))

end Dobrowolski.TraceOrbit
