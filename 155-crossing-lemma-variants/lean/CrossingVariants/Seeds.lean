import CrossingVariants.FairCut
import CrossingVariants.LatticeRule
namespace CrossingVariants

def oddSeed : Line := ⟨1,3⟩
def cutSeed : Line := ⟨1,2⟩
def pairSeed : Line := ⟨4,18⟩
def angeliniSeed : Line := ⟨3,17/2⟩
def triSeed : Line := ⟨2,5⟩
def squareSeed : Line := ⟨2,65/14⟩
def girthSeed : Line := ⟨2,61/15⟩

def starBase := replayLine oddSeed 2 4 1
def angeliniBase := latticeLine angeliniSeed 1 (1/200)
def biPeel := replayLine angeliniSeed 4 4 1
def biBase := latticeLine biPeel 1 (1/300)
def triBase (w : Q) := replayLine triSeed 3 4 w
def squareBase := latticeLine squareSeed 1 (1/120)
def squareReplay := replayLine squareBase 3 (3929/1000) (78/100)
def girthBase := latticeLine girthSeed 1 (1/400)

theorem star_base {S} (F : DrawingSemantics S) (seed : Valid S oddSeed) (cap : F.DegreeCap 2 4) :
    Valid S starBase := F.marked (by decide) seed cap (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem angelini_base {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) : Valid S angeliniBase := by
  apply lattice_rule F seed (by decide) 3 <;> decide +kernel

theorem bi_base {S} (F : DrawingSemantics S) (seed : Valid S angeliniSeed) (cap : F.DegreeCap 4 4) :
    Valid S biBase := by
  have H : Valid S biPeel := F.marked (by decide) seed cap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lattice_rule F H (by decide) 4 <;> decide +kernel

theorem tri_base {S} (F : DrawingSemantics S) (seed : Valid S triSeed) (cap : F.DegreeCap 3 4)
    {w : Q} (hw : 0 < w) (hu : w ≤ 1) : Valid S (triBase w) :=
  F.marked (by decide) seed cap hw hu (by decide +kernel)

theorem square_base {S} (F : DrawingSemantics S) (seed : Valid S squareSeed) : Valid S squareBase := by
  apply lattice_rule F seed (by decide) 2 <;> decide +kernel

theorem girth_base {S} (F : DrawingSemantics S) (seed : Valid S girthSeed) : Valid S girthBase := by
  apply lattice_rule F seed (by decide) 2 <;> decide +kernel

/-- The published cap is stated as a cube; take the rational upper rounding in Lean. -/
def DegreeCubeCap {S} (F : DrawingSemantics S) (r : Nat) (C : Q) :=
  ∀ {n m X} (d : S n m X), let P := F.presentation d
    ∀ ys : List Nat, ys.Nodup → (∀ i ∈ ys, i ∈ P.edges) →
      (∀ i ∈ ys, (ys.filter (P.crosses i)).length < r) → (ys.length : Q)^3 ≤ C*n^3

theorem cube_order {a b : Q} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^3 ≤ b^3) : a ≤ b := by
  apply Classical.byContradiction; intro ng
  have h₁ := Rat.mul_lt_mul_of_pos_right (show b<a by grind) (show 0<a by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (show b≤a by grind) hb
  have h₃ := Rat.mul_lt_mul_of_pos_right (show b*b<a*a by grind) (show 0<a by grind)
  have h₄ := Rat.mul_le_mul_of_nonneg_left (show b≤a by grind) (Rat.mul_nonneg hb hb)
  grind

theorem square_replay {S} (F : DrawingSemantics S) (seed : Valid S squareSeed)
    (cap : DegreeCubeCap F 3 (190125/3136)) : Valid S squareReplay := by
  have capped : F.DegreeCap 3 (3929/1000) := by
    intro n m X d P ys nd mem low
    have hn : 0 ≤ n := by rw [← F.vertexCount d]; exact_mod_cast Nat.zero_le _
    have small := cap d ys nd mem low
    have round := Rat.mul_le_mul_of_nonneg_right (show (190125/3136 : Q) ≤ (3929/1000)^3 by decide +kernel) (Rat.pow_nonneg (n := 3) hn)
    apply cube_order (by exact_mod_cast Nat.zero_le _) (Rat.mul_nonneg (by decide +kernel) hn)
    exact Rat.le_trans small (Rat.le_trans round (by grind))
  intro n m X mem
  exact F.marked (p := 78/100) (by decide) (square_base F seed) capped (by decide +kernel) (by decide +kernel) (by decide +kernel) mem

theorem weak_cut_line {S B} (F : DrawingSemantics S) (C : BipartiteCuts F B) (seed : Valid B cutSeed) :
    Valid S ⟨2,8⟩ := by
  intro n m X mem; have H := fair_cut F C seed mem
  change (2*(1 : Q))*m-(4*2)*n ≤ X at H
  change 2*m-8*n ≤ X; grind
end CrossingVariants
