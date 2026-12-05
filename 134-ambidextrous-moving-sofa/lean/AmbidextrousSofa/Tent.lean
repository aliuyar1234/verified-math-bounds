import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AmbidextrousSofa.Ordered

/-- Integrate the increasing arm on [l,p] and the decreasing arm on [p,r]. -/
noncomputable def armIntegral (t n b c l r p : ℝ) : ℝ :=
  t*(p^2-l^2)/2 - b*(p-l) + n*((r-p)-(r^2-p^2)/2) - c*(r-p)

noncomputable def clippedPeak (t n b c l r : ℝ) : ℝ :=
  max l (min r ((n-c+b)/(t+n)))

theorem clippedPeak_mem {t n b c l r : ℝ} (hlr : l ≤ r) :
    clippedPeak t n b c l r ∈ Set.Icc l r :=
  ⟨le_max_left .., max_le hlr (min_le_left ..)⟩

/-- First-order condition for a constrained minimum, including both endpoints. -/
theorem clippedPeak_firstOrder {t n b c l r p : ℝ} (hk : 0 < t+n)
    (hp : p ∈ Set.Icc l r) :
    0 ≤ ((t+n)*clippedPeak t n b c l r - (n-c+b))*(p-clippedPeak t n b c l r) := by
  let a := (n-c+b)/(t+n)
  have he : (t+n)*a = n-c+b := by dsimp [a]; field_simp
  change 0 ≤ ((t+n)*max l (min r a) - (n-c+b))*(p-max l (min r a))
  by_cases h : a ≤ l
  · rw [max_eq_left ((min_le_right r a).trans h)]
    apply mul_nonneg _ (sub_nonneg.mpr hp.1)
    rw [← he]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hk.le)
  · by_cases h' : r ≤ a
    · rw [min_eq_left h', max_eq_right (hp.1.trans hp.2)]
      apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr hp.2)
      rw [← he]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h' hk.le)
    · rw [min_eq_right (le_of_not_ge h'), max_eq_right (le_of_not_ge h), he]
      simp

theorem clippedPeak_minimizes {t n b c l r p : ℝ} (hk : 0 < t+n)
    (hp : p ∈ Set.Icc l r) :
    armIntegral t n b c l r (clippedPeak t n b c l r) ≤ armIntegral t n b c l r p := by
  have h := clippedPeak_firstOrder (b := b) (c := c) hk hp
  unfold armIntegral
  nlinarith only [h, mul_nonneg hk.le (sq_nonneg (p-clippedPeak t n b c l r))]

/-- Global quadratic lower support along a fixed segment. The two linear
coefficients are the arm lengths at the reference. -/
theorem fixedSegment_support {t n b c B C l r p : ℝ} (hk : 0 < t+n)
    (hp : p ∈ Set.Icc l r) :
    let q := clippedPeak t n B C l r
    armIntegral t n B C l r q - (q-l)*(b-B) - (r-q)*(c-C)
        - ((b-B)-(c-C))^2/(2*(t+n)) ≤ armIntegral t n b c l r p := by
  let q := clippedPeak t n B C l r
  change _ - _ / (2*(t+n)) ≤ _
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*(t+n))]
  have h₁ : 0 ≤ ((t+n)*q-(n-C+B))*(p-q) := clippedPeak_firstOrder hk hp
  have h₂ := mul_nonneg hk.le h₁
  have h₃ := sq_nonneg ((t+n)*(p-q)-((b-B)-(c-C)))
  change (armIntegral t n B C l r q - _ - _ - _) * _ ≤ _
  unfold armIntegral
  nlinarith only [h₂, h₃]

/-- Serial combination of edge energies. -/
theorem two_edge_energy {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (u+v)^2/(a+b) ≤ u^2/a + v^2/b := by
  field_simp
  nlinarith only [sq_nonneg (b*u-a*v)]

/-- The central integral plus the single edge connecting the two slope nodes. -/
noncomputable def oneTentEnergy (t n b c l r : ℝ) : ℝ :=
  (b-c)^2/(2*(t+n)) + armIntegral t n b c l r (clippedPeak t n b c l r)

theorem oneTent_tangent {t n l r : ℝ} (hk : 0 < t+n) (hlr : l ≤ r)
    (b c B C : ℝ) :
    let q := clippedPeak t n B C l r
    let d := (B-C)/(t+n)
    oneTentEnergy t n B C l r + (d-(q-l))*(b-B) + (-d-(r-q))*(c-C)
      ≤ oneTentEnergy t n b c l r := by
  dsimp only
  have h := fixedSegment_support (b:=b) (c:=c) (B:=B) (C:=C) hk
    (clippedPeak_mem (t:=t) (n:=n) (b:=b) (c:=c) hlr)
  dsimp only at h
  have hdiff : (b-c)^2/(2*(t+n)) = (B-C)^2/(2*(t+n)) +
      (B-C)/(t+n)*((b-B)-(c-C)) + ((b-B)-(c-C))^2/(2*(t+n)) := by
    field_simp
    ring
  unfold oneTentEnergy
  linarith only [h, hdiff]

theorem oneTent_convex {t n l r : ℝ} (hk : 0 < t+n) (hlr : l ≤ r)
    (b₁ c₁ b₂ c₂ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    oneTentEnergy t n (u*b₁+v*b₂) (u*c₁+v*c₂) l r ≤
      u*oneTentEnergy t n b₁ c₁ l r + v*oneTentEnergy t n b₂ c₂ l r := by
  let B := u*b₁+v*b₂
  let C := u*c₁+v*c₂
  let E := oneTentEnergy t n B C l r
  let q := clippedPeak t n B C l r
  let d := (B-C)/(t+n)
  let A := d-(q-l)
  let G := -d-(r-q)
  have h₁ : E+A*(b₁-B)+G*(c₁-C) ≤ _ := oneTent_tangent hk hlr b₁ c₁ B C
  have h₂ : E+A*(b₂-B)+G*(c₂-C) ≤ _ := oneTent_tangent hk hlr b₂ c₂ B C
  have hsum : u*(E+A*(b₁-B)+G*(c₁-C))+v*(E+A*(b₂-B)+G*(c₂-C)) = E := by
    calc
      _ = (u+v)*E + A*(B-(u+v)*B) + G*(C-(u+v)*C) := by dsimp [B,C]; ring
      _ = E := by rw [huv]; ring
  change E ≤ _
  rw [← hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)

end AmbidextrousSofa.Ordered
