import Dobrowolski.PoweredResultant
import Dobrowolski.DeterminantFactors

namespace Dobrowolski

open OrbitDescent TraceOrbit Polynomial Finset

noncomputable def powerNode (z : K) (n : ℕ) (u : conjugates z) : ℂ :=
  ((u.val : K) : ℂ)^n

private theorem mem_complex_orbit {z : K} (hi : IsIntegral ℤ z) (u : conjugates z) :
    ((u.val : K) : ℂ) ∈ (minpoly ℤ z).aroots ℂ := by
  rw [complex_roots hi]
  exact Multiset.mem_map.mpr ⟨_,u.prop,rfl⟩

theorem powerOrbit_injective {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (hn : ∀ n ∈ ns, 0 < n) :
    Function.Injective (fun p : ↥ns × ↥(conjugates z) => powerNode z p.1 p.2) := by
  rintro ⟨⟨a,ha⟩,u⟩ ⟨⟨b,hb⟩,v⟩ he
  obtain ⟨hu,hab⟩ := hs _ (mem_complex_orbit hi u) _ (mem_complex_orbit hi v)
    a b (hn _ ha) (hn _ hb) he
  exact Prod.ext (Subtype.ext hab) (Subtype.ext (Subtype.ext hu))

theorem powerOrbit_polynomial {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    {n : ℕ} (hn : 0 < n) :
    (minpoly ℤ (z^n)).map (Int.castRingHom ℂ) = rootProduct univ (powerNode z n) := by
  classical
  have he := orbit_image (fun x : K => x^n) (fun σ x => map_pow σ x n) z
  have hinj : Set.InjOn (fun x : K => x^n) (conjugates z) := by
    intro x hx y hy hxy
    apply (algebraMap K ℂ).injective
    refine (hs _ (mem_complex_orbit hi ⟨x,hx⟩) _ (mem_complex_orbit hi ⟨y,hy⟩) n n hn hn ?_).1
    exact (map_pow (algebraMap K ℂ) x n).symm.trans
      ((congrArg (algebraMap K ℂ) hxy).trans (map_pow _ _ _))
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic (hi.pow n)).map _)]
  change (((minpoly ℤ (z^n)).aroots ℂ).map _).prod = _
  rw [complex_roots (hi.pow n),Multiset.map_map]
  change (∏ x ∈ conjugates (z^n), (X-C ((algebraMap K ℂ) x))) = _
  rw [← he,prod_image hinj]
  unfold rootProduct
  rw [Finset.prod_subtype (conjugates z) (fun _ => Iff.rfl)]
  apply prod_congr rfl
  intro j _
  rw [map_pow]
  rfl

/-- Equation for the full confluent determinant using the actual powered
minimal polynomials of one separated algebraic integer. -/
theorem powerOrbit_determinant {z : K} (hi : IsIntegral ℤ z) (hs : PowerSeparated (minpoly ℤ z))
    (ns : Finset ℕ) (hn : ∀ n ∈ ns, 0 < n) (m : ↥ns → ℕ)
    {N : ℕ} (l : Fin N → ↥ns × ↥(conjugates z))
    (hc : ∀ q : ↥ns × ↥(conjugates z), (univ.filter (fun k => l k=q)).card = m q.1) :
    let F (i : ↥ns) := (minpoly ℤ (z^i.val)).map (Int.castRingHom ℂ)
    ‖(confluentMatrix (fun j => powerNode z (l j).1 (l j).2)).det‖^2 =
      ∏ i, ∏ j, (if i=j then ‖(F i).discr‖ else ‖(F i).resultant (F j)‖)^(m i*m j) :=
  confluent_arithmetic_factors l (fun (i : ↥ns) => powerNode z i.val)
    (powerOrbit_injective hi hs ns hn) m hc _ (fun i => powerOrbit_polynomial hi hs (hn _ i.prop))

end Dobrowolski
