import CrossingVariants.Lattice
namespace CrossingVariants

def offset (b : Q) (q : Nat) := (q : Q)*b-(((q : Q)*b).floor : Q)

theorem offset_range (b : Q) (q : Nat) : 0 ≤ offset b q ∧ offset b q < 1 := by
  have lower := Rat.floor_le ((q : Q)*b)
  have upper := Rat.lt_floor_add_one ((q : Q)*b)
  rw [Rat.intCast_add] at upper; unfold offset; grind

/-- Integer degrees and crossing incidences give the translated lattice
as soon as q times the slope is integral. -/
theorem gain_on_lattice (a b : Q) (q d x : Nat) (hq : 0 < q)
    (u : Int) (slope : (q : Q)*a = u) :
    ∃ z : Int, (x : Q)-a*d+b = (1/(q : Q))*(offset b q+z) := by
  refine ⟨(q : Int)*x-u*d+((q : Q)*b).floor,?_⟩
  have hn : (q : Q) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have inv := Rat.div_mul_cancel (a := 1) hn
  unfold offset
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
  grind

theorem gain_lattice_bound (a b : Q) (q d x : Nat) (hq : 0 < q)
    (u : Int) (slope : (q : Q)*a = u) :
    let g : Q := x-a*d+b
    let θ := offset b q
    θ*g+(1/(q : Q))*θ*(1-θ) ≤ max 0 g := by
  obtain ⟨z,hz⟩ := gain_on_lattice a b q d x hq u slope
  obtain ⟨hl,hu⟩ := offset_range b q
  have qp : (0 : Q) < q := by exact_mod_cast hq
  have pn : (0 : Q) ≤ 1/(q : Q) := by
    apply Rat.le_of_mul_le_mul_right (c := (q : Q)) _ qp; rw [Rat.div_mul_cancel (by grind)]; grind
  dsimp only; rw [hz]; exact lattice_secant pn hl (Rat.le_of_lt hu) z
end CrossingVariants
