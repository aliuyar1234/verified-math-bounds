import Grothendieck.BinnedMoments

open scoped BigOperators

namespace Grothendieck

structure Enclosure where
  center : ℚ
  error : ℚ
  deriving DecidableEq

namespace Enclosure

def Contains (v : Enclosure) (x : ℝ) : Prop := |x-(v.center:ℝ)| ≤ v.error

def exactValue (a : ℚ) : Enclosure := ⟨a,0⟩
def plus (a b : Enclosure) : Enclosure := ⟨a.center+b.center,a.error+b.error⟩
def times (a b : Enclosure) : Enclosure :=
  ⟨a.center*b.center, |a.center| * b.error + a.error*(|b.center|+b.error)⟩
def sum {ι : Type*} (s : Finset ι) (f : ι → Enclosure) : Enclosure :=
  ⟨∑ i ∈ s, (f i).center, ∑ i ∈ s, (f i).error⟩

theorem exact_contains (a : ℚ) : (exactValue a).Contains (a:ℝ) := by simp [Contains,exactValue]

theorem times_contains {a b : Enclosure} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (times a b).Contains (x*y) := by
  unfold Contains at *
  simp only [times,Rat.cast_mul,Rat.cast_add,Rat.cast_abs]
  have hb : |y|≤|((b.center:ℝ))|+b.error := by
    calc |y| = |(b.center:ℝ)+(y-b.center)| := by ring_nf
         _ ≤ |((b.center:ℝ))|+|y-b.center| := abs_add_le _ _
         _ ≤ _ := by linarith
  rw [show x*y-(a.center:ℝ)*b.center=(a.center:ℝ)*(y-b.center)+(x-a.center)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem sum_contains {ι : Type*} (s : Finset ι) (f : ι → Enclosure) (g : ι → ℝ)
    (h : ∀ i∈s, (f i).Contains (g i)) : (sum s f).Contains (∑ i∈s, g i) := by
  unfold sum Contains
  simp only [Rat.cast_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

end Enclosure

namespace Harmonic

/-- Rational enclosure for a single physical radial moment; precision is the
number of terms in the integrated exponential polynomial. -/
def wickEnclosure (lo hi : ℚ) (a b precision : ℕ) : Enclosure :=
  Enclosure.sum (Finset.range (min a b+1)) fun k =>
    (Enclosure.exactValue (2*(wickWeight a b k : ℚ))).times
      ⟨Radial.center lo hi ((a-k)+(b-k)+1) precision, Radial.radius lo hi ((a-k)+(b-k)+1) precision⟩

theorem wickEnclosure_contains {lo hi : ℚ} (hl : 0≤lo) (hh : lo≤hi) (a b n : ℕ) (hn : 2*hi^2≤n+1) :
    (wickEnclosure lo hi a b n).Contains (wickCell lo hi a b) := by
  apply Enclosure.sum_contains
  intro k _
  apply Enclosure.times_contains
  · convert! Enclosure.exact_contains (2*(wickWeight a b k : ℚ)) using 1
    push_cast; rfl
  · exact Radial.moment_enclosure hl hh _ n hn

def momentEnclosure (i : Fin 96) (m : ℤ) (a b n : ℕ) : Enclosure :=
  if m+a-b=0 then wickEnclosure (edge i.castSucc) (edge i.succ) a b n else Enclosure.exactValue 0

private theorem maxEdge (i : Fin 96) : 2*(edge i.succ)^2≤72 := by
  have h : ∀ j : Fin 96, 2*(edge j.succ)^2≤72 := by decide +kernel
  exact h i

theorem momentEnclosure_contains (i : Fin 96) (m : ℤ) (a b n : ℕ) (hn : 71≤n) :
    (momentEnclosure i m a b n).Contains (binMoment i m a b) := by
  unfold momentEnclosure binMoment
  split
  · apply wickEnclosure_contains (edge_nonneg _) (edge_increasing _)
    exact (maxEdge i).trans (by exact_mod_cast (show 72≤n+1 by omega))
  · simpa using Enclosure.exact_contains 0

def projectionEnclosure (s : Array ℤ) (a b c d n : ℕ) : Enclosure :=
  Enclosure.sum Finset.univ fun i : Fin 96 => Enclosure.sum Finset.univ fun j : Fin 96 =>
    Enclosure.sum Finset.univ fun k : Fin 97 => (Enclosure.exactValue (coefficient s i j k)).times
      ((momentEnclosure i (mode k) a b n).times (momentEnclosure j (1-mode k) c d n))

theorem projectionEnclosure_contains (s : Array ℤ) (a b c d n : ℕ) (hn : 71≤n) :
    (projectionEnclosure s a b c d n).Contains (binProjection s a b c d) := by
  apply Enclosure.sum_contains
  intro i _
  apply Enclosure.sum_contains
  intro j _
  apply Enclosure.sum_contains
  intro k _
  exact Enclosure.times_contains (Enclosure.exact_contains _) (Enclosure.times_contains
    (momentEnclosure_contains _ _ _ _ _ hn) (momentEnclosure_contains _ _ _ _ _ hn))

/-- The probability and integral definitions have a rational enclosure at every
order. The square is taken after summing all radial and angular cells. -/
theorem projectionEnergy_enclosure (s : Array ℤ) (a b c d n : ℕ) (hn : 71≤n) :
    let v := projectionEnclosure s a b c d n
    (v.times v).Contains (projectionEnergy (binnedRule s) a b c d) := by
  rw [binnedRule_energy,pow_two]
  exact Enclosure.times_contains (projectionEnclosure_contains _ _ _ _ _ _ hn)
    (projectionEnclosure_contains _ _ _ _ _ _ hn)

end Harmonic
end Grothendieck
