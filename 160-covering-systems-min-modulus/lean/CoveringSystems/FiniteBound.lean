import CoveringSystems.CubicCut

namespace CoveringSystems.R4
open DivisorModel

theorem minimum_modulus_of_finite_bound
    (upper : ∀ H, 300000000 ≤ H →
      jointCost 13225 (finiteStages 300000000 H) [1]*2^54 < 18013876246119088)
    (S : List (Nat × Int))
    (hmod : ∀ p ∈ S, 1 < p.1)
    (hdist : (S.map Prod.fst).Nodup)
    (hcov : ∀ n : Int, ∃ p ∈ S, (p.1 : Int) ∣ (n - p.2)) :
    ∃ p ∈ S, p.1 ≤ 13224 := by
  apply Classical.byContradiction
  intro hn
  have large (p) (hp : p ∈ S) : 13225 ≤ p.1 := by
    by_cases h : p.1 ≤ 13224
    · exact False.elim (hn ⟨p,hp,h⟩)
    · omega
  let H := max (period S) 300000000
  have lo : 300000000 ≤ H := Nat.le_max_right .. 
  have forced := finite_numerical_obstruction hmod hdist hcov large (Nat.le_max_left ..) lo
  have limit := upper H lo
  grind only

end CoveringSystems.R4
