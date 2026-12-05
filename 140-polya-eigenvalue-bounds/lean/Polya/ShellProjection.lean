import Polya.Shell
import Polya.BernsteinBounds

noncomputable section
namespace Polya.Shell

/-- Two marginal segments of one radial shell in the integer units used by
the certificates. -/
structure Piece where
  firstRate : ℕ
  secondRate : ℕ
  firstLength : ℕ
  secondLength : ℕ

def Piece.segments (s : Piece) := [(s.firstRate,s.firstLength),(s.secondRate,s.secondLength)]

/-- The two inequalities returned by the support calculation in each
shell precede the reduction to the finite allocation program. -/
structure Enclosure (s : Piece) (m g : ℝ) : Prop where
  mass_nonneg : 0 ≤ m
  cap : m ≤ (s.firstLength:ℝ)+s.secondLength
  first : g ≤ s.firstRate*m
  second : ∃ c : ℝ, g ≤ c+s.secondRate*m ∧
    (s.secondLength=0 ∨ c ≤ ((s.firstRate:ℝ)-s.secondRate)*s.firstLength)

inductive ShellTotals : List Piece → ℝ → ℝ → Prop
  | nil : ShellTotals [] 0 0
  | cons {rest m g s x y} : ShellTotals rest m g → Enclosure s x y →
      ShellTotals (s::rest) (m+x) (g+y)

theorem ShellTotals.allocate {ss : List Piece} {m g : ℝ} (h : ShellTotals ss m g) :
    ∃ G, g ≤ G ∧ Allocation (ss.flatMap Piece.segments) m G := by
  induction h with
  | nil => exact ⟨0,le_rfl,Allocation.nil⟩
  | @cons rest m g s x y prev enc ih =>
    obtain ⟨G,hG,alloc⟩ := ih
    obtain ⟨c,hc,hk⟩ := enc.second
    let x1 := min x (s.firstLength:ℝ)
    let x2 := max 0 (x-(s.firstLength:ℝ))
    have xs : x1+x2 = x := by dsimp [x1,x2]; rcases le_total x (s.firstLength:ℝ) with h|h <;> simp [h]
    have h1 : 0 ≤ x1 := le_min enc.mass_nonneg (Nat.cast_nonneg _)
    have h2 : x2 ≤ (s.secondLength:ℝ) := max_le (Nat.cast_nonneg _) (by linarith [enc.cap])
    have cost : y ≤ s.firstRate*x1+s.secondRate*x2 := by
      apply Bernstein.shell_envelope enc.cap enc.first hc
      rcases hk with h|h
      · left; simp [h]
      · exact Or.inr h
    let total := G + s.secondRate*x2 + s.firstRate*x1
    refine ⟨total,by dsimp [total]; linarith,?_⟩
    have hh := Allocation.cons (rate := s.firstRate) (cap := s.firstLength) (Allocation.cons (rate := s.secondRate) (cap := s.secondLength) alloc x2 (le_max_left ..) h2) x1 h1 (min_le_right ..)
    rw [show m+x2+x1=m+x by linarith] at hh
    exact hh

theorem feasible_of_shell_enclosures {ss : List Piece} {charge cash scale : ℕ} {M tail m g : ℝ}
    (scalePos : 0 < scale) (tailPos : 0 ≤ tail) (loads : ShellTotals ss m g)
    (mass : M*scale = m+tail*scale) (budget : charge*(M*scale) ≤ cash*(scale:ℝ)+g) :
    Feasible (ss.flatMap Piece.segments) charge cash scale M tail := by
  obtain ⟨G,hg,alloc⟩ := loads.allocate
  exact ⟨scalePos,tailPos,m,G,alloc,mass,by linarith⟩

end Polya.Shell
