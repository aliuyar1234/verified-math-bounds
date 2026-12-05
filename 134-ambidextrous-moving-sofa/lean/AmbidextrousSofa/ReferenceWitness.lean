import AmbidextrousSofa.OrderedIntegral
import AmbidextrousSofa.CutEnergy

namespace AmbidextrousSofa.Ordered
open Set MeasureTheory

noncomputable def apex (t n b c : ℝ) := (n-c+b)/(t+n)
noncomputable def primitive (t n b c x : ℝ) : ℝ :=
  risePrimitive t b x-(t+n)*(max 0 (x-apex t n b c))^2/2

theorem primitive_left {t n b c x : ℝ} (h : x ≤ apex t n b c) :
    primitive t n b c x = risePrimitive t b x := by simp [primitive,max_eq_left (sub_nonpos.mpr h)]

theorem primitive_right {t n b c x : ℝ} (hk : 0 < t+n) (h : apex t n b c ≤ x) :
    primitive t n b c x = fallPrimitive n c x+peakEnergy t n b c (apex t n b c) := by
  let a := apex t n b c
  have he : (t+n)*a=n-c+b := by dsimp [a,apex]; field_simp
  rw [primitive,max_eq_right (sub_nonneg.mpr h)]
  change risePrimitive t b x-_*(x-a)^2/2 = fallPrimitive n c x+peakEnergy t n b c a
  unfold peakEnergy risePrimitive fallPrimitive
  nlinarith only [congrArg (fun w : ℝ => w*(x-a)) he]

theorem primitive_diff {t n b c l r : ℝ} (hk : 0 < t+n) (hlr : l ≤ r) :
    (∫ x in l..r, tent t n b c x) = primitive t n b c r-primitive t n b c l := by
  rw [integral_tent hk hlr,arm_decomposition]
  let a := apex t n b c
  by_cases ha : a ≤ l
  · rw [primitive_right hk (ha.trans hlr),primitive_right hk ha]
    have hq : clippedPeak t n b c l r=l := max_eq_left ((min_le_right r a).trans ha)
    rw [hq]
    unfold peakEnergy
    ring
  · by_cases hr : r ≤ a
    · rw [primitive_left hr,primitive_left (hlr.trans hr)]
      have hq : clippedPeak t n b c l r=r := by
        change max l (min r a)=r
        rw [min_eq_left hr,max_eq_right hlr]
      rw [hq]
      unfold peakEnergy
      ring
    · rw [primitive_right hk (le_of_not_ge hr),primitive_left (le_of_not_ge ha)]
      have hq : clippedPeak t n b c l r=a := by
        change max l (min r a)=a
        rw [min_eq_right (le_of_not_ge hr),max_eq_right (le_of_not_ge ha)]
      rw [hq]
      ring

private theorem quadratic_ceiling (A B C l r x M : ℝ) (hA : 0 ≤ A) (hx : x ∈ Icc l r)
    (h₁ : A*l^2+B*l+C ≤ M) (h₂ : A*r^2+B*r+C ≤ M) :
    A*x^2+B*x+C ≤ M := by
  rcases (hx.1.trans hx.2).lt_or_eq with h | he
  · have hh := mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2)
    have hleft := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hx.2)
    have hright := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx.1)
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) hh,hleft,hright]
  · have h' : x=l := hx.1.antisymm' (he ▸ hx.2)
    simpa [h'] using h₁

/-- A direct optimality check for a switch between two adjacent active
labels. The two outside regimes are convex quadratics. -/
theorem reference_switch_ceiling {t n b c T N B C l r x y : ℝ}
    (hk : 0 < t+n) (hK : 0 < T+N) (ht : T ≤ t) (hn : n ≤ N)
    (hd : 0 ≤ n+T) (hap : apex t n b c ≤ x) (hAp : x ≤ apex T N B C)
    (hs : n*(1-x)-c=T*x-B) (hy : y ∈ Icc l r)
    (hl : primitive t n b c l-primitive T N B C l ≤ primitive t n b c x-primitive T N B C x)
    (hr : primitive t n b c r-primitive T N B C r ≤ primitive t n b c x-primitive T N B C x) :
    primitive t n b c y-primitive T N B C y ≤ primitive t n b c x-primitive T N B C x := by
  let a := apex t n b c
  let A := apex T N B C
  let F := fun w => primitive t n b c w-primitive T N B C w
  have aA : a ≤ A := hap.trans hAp
  have mid (w : ℝ) (h : w ∈ Icc a A) : F w ≤ F x := by
    dsimp [F]
    rw [primitive_right hk h.1,primitive_left h.2,primitive_right hk hap,primitive_left hAp]
    unfold fallPrimitive risePrimitive
    nlinarith only [mul_nonneg hd (sq_nonneg (w-x)),congrArg (fun z : ℝ => z*(w-x)) hs]
  have low (w : ℝ) (hw : w ≤ a) : F w = ((t-T)/2)*w^2+(B-b)*w+0 := by
    dsimp [F]
    rw [primitive_left hw,primitive_left (hw.trans aA)]
    unfold risePrimitive
    ring
  let K := peakEnergy t n b c a - peakEnergy T N B C A
  have high (w : ℝ) (hw : A ≤ w) :
      F w = ((N-n)/2)*w^2+(n-c-(N-C))*w+K := by
    dsimp [F]
    rw [primitive_right hk (aA.trans hw),primitive_right hK hw]
    dsimp only [K,a,A]
    unfold fallPrimitive
    ring
  change F y ≤ F x
  by_cases h : y ≤ a
  · have hleft : F l ≤ F x := hl
    have hh := mid a ⟨le_rfl,aA⟩
    rw [low l (hy.1.trans h)] at hleft
    rw [low a le_rfl] at hh
    rw [low y h]
    exact quadratic_ceiling _ _ _ l a y (F x) (by linarith) ⟨hy.1,h⟩ hleft hh
  · by_cases h' : A ≤ y
    · have hright : F r ≤ F x := hr
      have hh := mid A ⟨aA,le_rfl⟩
      rw [high r (h'.trans hy.2)] at hright
      rw [high A le_rfl] at hh
      rw [high y h']
      exact quadratic_ceiling _ _ _ A r y (F x) (by linarith) ⟨h',hy.2⟩ hh hright
    · exact mid y ⟨le_of_not_ge h,le_of_not_ge h'⟩

end AmbidextrousSofa.Ordered
