import CrossingVariants.Binomial
import CrossingVariants.Lattice

namespace CrossingVariants

structure Line where
  a : Q
  b : Q
  deriving Repr

def grid : Nat := 10^36

def weightBounds (a p : Q) (t k : Nat) : Interval :=
  let q := p^2
  let i := bounded_power grid (1-q) k
  let lo := weightValue a q t k i.lo
  let hi := weightValue a q t k i.hi
  ⟨min lo hi,max lo hi⟩

theorem weight_bounds_sound {a p : Q} {t : Nat} (lo : (t : Q) ≤ a) (hi : a ≤ (t : Q)+1)
    (hq : 0 < p^2) (hu : p^2 < 1) (k : Nat) :
    let b := weightBounds a p t k
    b.lo ≤ binomial (p^2) k (priority a) 0 ∧ binomial (p^2) k (priority a) 0 ≤ b.hi := by
  let q := p^2
  let i := bounded_power grid (1-q) k
  let w := weightValue a q t k
  let m := correctionSlope a q t k-tailWeight a t*(1-q)/(((k : Q)+1)*q)
  have affine (x y : Q) : w x-w y = (x-y)*m := by unfold w m weightValue; grind
  have ⟨_,lb,ub⟩ := bounded_power_sound (s := grid) (by decide) (b := 1-q) (by dsimp [q]; grind) k
  change i.lo ≤ (1-q)^k at lb; change (1-q)^k ≤ i.hi at ub
  rw [sampled_weight_closed lo hi hq hu]
  change min (w i.lo) (w i.hi) ≤ w ((1-q)^k) ∧ w ((1-q)^k) ≤ max (w i.lo) (w i.hi)
  have t₁ := affine ((1-q)^k) i.lo; have t₂ := affine i.hi ((1-q)^k)
  rcases (Rat.le_total (a := 0) (b := m)) with h|h
  · have := Rat.mul_nonneg (show 0 ≤ (1-q)^k-i.lo by grind) h
    have := Rat.mul_nonneg (show 0 ≤ i.hi-(1-q)^k by grind) h; grind
  · have := Rat.mul_nonneg (show 0 ≤ (1-q)^k-i.lo by grind) (show 0 ≤ -m by grind)
    have := Rat.mul_nonneg (show 0 ≤ i.hi-(1-q)^k by grind) (show 0 ≤ -m by grind); grind

def stepLo (a p : Q) (t k : Nat) := (weightBounds a p t k).lo-(weightBounds a p t (k+1)).hi
def stepHi (a p : Q) (t k : Nat) := (weightBounds a p t k).hi-(weightBounds a p t (k+1)).lo

end CrossingVariants
