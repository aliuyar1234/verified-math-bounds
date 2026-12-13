module

public import HerzogSchonheim.Four2520

/-! # The remaining incidences each involve at least four cosets -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Alt7
universe v

def viaThree : List (List ℕ × ℕ) :=
  [([6,8,9,10],24),([6,7,9,20],35),([6,7,9,10],25),([6,7,8,9],23),([4,6,7,9],19)]

theorem via_three : ∀ z ∈ viaThree, Enough z.1 z.2 := by
  intro z hz
  simp only [viaThree,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact four_bound (c := 8) (d := 10) (by decide) (by decide) (by decide)
  · exact four_bound (c := 20) (d := 7) (by decide) (by decide) (by decide)
  · exact four_bound (c := 10) (d := 7) (by decide) (by decide) (by decide)
  · exact four_bound (c := 8) (d := 7) (by decide) (by decide) (by decide)
  · exact four_bound (c := 4) (d := 7) (by decide) (by decide) (by decide)

def incidence := manual.filter fun z => decide (z.1.length ≠ 3 ∧ z ∉ viaThree)

theorem incidence_length : incidence.length = 33 := by decide +kernel

theorem of_incidence {n : ℕ} (hn : 0 < n) (hp : 5040 ∣ n)
    (hi : ∀ z ∈ incidence, Enough z.1 z.2) : Comparison.{0,v} (psi n) fee := by
  apply of_bounds hn hp
  intro z hz
  by_cases he : z.1.length = 3
  · exact triple_rows z hz he
  by_cases hv : z ∈ viaThree
  · exact via_three z hv
  exact hi z (List.mem_filter.mpr ⟨hz,decide_eq_true ⟨he,hv⟩⟩)

end HerzogSchonheim.Exponents.Alt7

