import SpencerDiscrepancy.Dual

/-! Symmetric perturbation with a fixed dual multiplier and a quadratic change in the clock. -/

namespace SpencerDiscrepancy.Dual

open Filter Topology

noncomputable section

/-- A local upper support is sufficient. The curvature can be taken from either side of a join. -/
def UpperSupport (g : ℝ → ℝ) (v slope curv : ℝ) : Prop :=
  ∀ᶠ h in 𝓝 (0 : ℝ), g (v+h) ≤ g v + slope*h + curv*h^2/2

theorem scalar_second_difference (g : ℝ → ℝ) (d α b u slope curv ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hs : UpperSupport g (b/Real.sqrt d) slope curv) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      let r := Real.sqrt (d-α*t^2)
      (g ((b+t*u)/r)/r + g ((b-t*u)/r)/r)/2 - g (b/Real.sqrt d)/Real.sqrt d ≤
        t^2 * ((α*(g (b/Real.sqrt d)+(b/Real.sqrt d)*slope)+curv*u^2) /
          (2*(Real.sqrt d)^3) + ε) := by
  let R := Real.sqrt d
  let r (t : ℝ) := Real.sqrt (d-α*t^2)
  let a (t : ℝ) := 1/r t
  let v := b/R
  let D (t : ℝ) := α/((R+r t)*R*r t)
  let coeff (t : ℝ) :=
    D t * g v + a t * D t * b * slope +
      a t * curv / 2 * (b^2*t^2*(D t)^2 + u^2*(a t)^2)
  have hR : 0 < R := Real.sqrt_pos.mpr hd
  have hr0 : r 0 = R := by simp [r,R]
  have hr : ContinuousAt r 0 := by dsimp [r]; fun_prop
  have har : ContinuousAt a 0 := continuousAt_const.div hr (hr0 ▸ hR.ne')
  have hD : ContinuousAt D 0 := by
    apply continuousAt_const.div (((continuousAt_const.add hr).mul_const R).mul hr)
    change (R+r 0)*R*r 0 ≠ 0
    rw [hr0]
    positivity
  have hcoeff : ContinuousAt coeff 0 := by dsimp [coeff]; fun_prop
  have hv : coeff 0 =
      (α*(g v+v*slope)+curv*u^2)/(2*R^3) := by
    dsimp [coeff,a,D]
    rw [hr0]
    dsimp [v]
    field_simp
    ring
  have hclose := hcoeff.eventually_lt (continuousAt_const :
    ContinuousAt (fun _ : ℝ ↦ (α*(g v+v*slope)+curv*u^2)/(2*R^3)+ε) 0)
    (by rw [hv]; linarith)
  have hvary (s : ℝ) : Tendsto (fun t ↦ b*t^2*D t+s*t*a t) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t ↦ b*t^2*D t+s*t*a t) 0 := by fun_prop
    simpa using hc.tendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < d-α*t^2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ ↦ d-α*t^2))).mem_nhds
      (by simpa using hd)
  filter_upwards [hpos,hclose,(hvary u).eventually hs,(hvary (-u)).eventually hs] with t ht hc hplusBound hminusBound
  dsimp only
  have hrt : 0 < r t := Real.sqrt_pos.mpr ht
  have hdR : R^2 = d := Real.sq_sqrt hd.le
  have hdr : (r t)^2 = d-α*t^2 := Real.sq_sqrt ht.le
  have ha : a t - 1/R = t^2*D t := by
    dsimp [a,D]
    have hn : R+r t ≠ 0 := by positivity
    field_simp
    nlinarith
  have hplus (s : ℝ) : v + (b*t^2*D t+s*t*a t) = (b+t*s)/r t := by
    dsimp [v]
    calc b/R + (b*t^2*D t+s*t*a t) = (b+t*s)*a t := by
           linear_combination -b*ha
         _ = _ := by dsimp [a]; ring
  rw [hplus] at hplusBound hminusBound
  have hnn := (one_div_pos.mpr hrt).le
  change (g ((b+t*u)/r t)/r t + g ((b-t*u)/r t)/r t)/2 - g v/R ≤ _
  calc _ ≤ t^2*coeff t := by
         have hsum := add_le_add (mul_le_mul_of_nonneg_right hplusBound hnn)
           (mul_le_mul_of_nonneg_right hminusBound hnn)
         rw [show b+t*(-u) = b-t*u by ring] at hsum
         change (g ((b+t*u)/r t)*a t + g ((b-t*u)/r t)*a t) ≤ _ at hsum
         dsimp [coeff]
         dsimp [a] at hsum ha ⊢
         linear_combination hsum/2 + g v*ha
       _ ≤ _ := mul_le_mul_of_nonneg_left hc.le (sq_nonneg t)

/-- Local strong concavity of the primal atom transfers to the conjugate by completing a square. -/
theorem upperSupport_of_primal (f g Z : ℝ → ℝ) (v w : ℝ) (hw : 0 < w)
    (hZ : ContinuousAt Z v)
    (hconj : ∀ᶠ v' in 𝓝 v, g v' = f (Z v')-v'*Z v')
    (hlocal : ∀ᶠ z' in 𝓝 (Z v),
      f z' ≤ f (Z v)+v*(z'-Z v)-(z'-Z v)^2/(2*w)) :
    UpperSupport g v (-Z v) w := by
  have he := hconj.self_of_nhds
  have hshift : Tendsto (fun h : ℝ ↦ v+h) (𝓝 0) (𝓝 v) := by
    have hc : ContinuousAt (fun h : ℝ ↦ v+h) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto
  filter_upwards [hshift.eventually hconj, (hZ.tendsto.comp hshift).eventually hlocal]
    with h he' hf
  rw [he',he]
  have hquad : 0 ≤ (Z (v+h)-Z v+w*h)^2/(2*w) := by positivity
  have hid : (Z (v+h)-Z v+w*h)^2/(2*w) =
      (Z (v+h)-Z v)^2/(2*w)+(Z (v+h)-Z v)*h+w*h^2/2 := by field_simp; ring
  simp only [Function.comp_apply] at hf
  linarith only [hf,hquad,hid]

/-- Sum the fixed-multiplier supports and return to the primal supremum at both perturbed points. -/
theorem potential_second_difference {I : Type*} [Fintype I] [Nonempty I]
    (f g : ℝ → ℝ) (y u slope curv : I → ℝ) (d α lam ε : ℝ)
    (hd : 0 < d) (hε : 0 < ε) (hl : ∀ i, y i < lam)
    (hs : ∀ v z : ℝ, 0 < v → 0 ≤ z → f z-v*z ≤ g v)
    (he : potential f y d = dualValue g y d lam)
    (hlocal : ∀ i, UpperSupport g ((lam-y i)/Real.sqrt d) (slope i) (curv i)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (potential f (fun i ↦ y i+t*u i) (d-α*t^2) +
        potential f (fun i ↦ y i-t*u i) (d-α*t^2))/2 - potential f y d ≤
        t^2 * ((∑ i, (α*(g ((lam-y i)/Real.sqrt d) + ((lam-y i)/Real.sqrt d)*slope i)
          + curv i*(u i)^2))/(2*(Real.sqrt d)^3) + ε) := by
  classical
  let δ := ε / Fintype.card I
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hrows := Filter.eventually_all.mpr fun i ↦
    scalar_second_difference g d α (lam-y i) (u i) (slope i) (curv i) δ hd hδ (hlocal i)
  have hy (a : ℝ) : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, y i+a*t*u i < lam :=
    Filter.eventually_all.mpr fun i ↦
      (isOpen_lt (by fun_prop : Continuous (fun t : ℝ ↦ y i+a*t*u i)) continuous_const).mem_nhds
        (by simpa using hl i)
  have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < d-α*t^2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun t : ℝ ↦ d-α*t^2))).mem_nhds
      (by simpa using hd)
  filter_upwards [hp,hy 1,hy (-1),hrows] with t ht h₁ h₂ hbound
  have hplus := weak_duality f g (fun i ↦ y i+t*u i) ht (lam := lam) (by simpa using h₁) hs
  have hminus := weak_duality f g (fun i ↦ y i-t*u i) ht (lam := lam) (by
    simpa [sub_eq_add_neg] using h₂) hs
  rw [he]
  apply le_trans (show _ ≤ (dualValue g (fun i ↦ y i+t*u i) (d-α*t^2) lam +
      dualValue g (fun i ↦ y i-t*u i) (d-α*t^2) lam)/2 - dualValue g y d lam by linarith)
  unfold dualValue
  let r := Real.sqrt (d-α*t^2)
  let A (i : I) := g (((lam-y i)+t*u i)/r)/r
  let B (i : I) := g (((lam-y i)-t*u i)/r)/r
  let C (i : I) := g ((lam-y i)/Real.sqrt d)/Real.sqrt d
  let K (i : I) := α*(g ((lam-y i)/Real.sqrt d) + ((lam-y i)/Real.sqrt d)*slope i)
      + curv i*(u i)^2
  have hh (i : I) : (A i+B i)/2-C i ≤ t^2*(K i/(2*(Real.sqrt d)^3)+δ) := hbound i
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [show (Fintype.card I : ℝ)*δ=ε by dsimp [δ]; field_simp] at hsum
  simp_rw [show ∀ i, lam-(y i+t*u i) = lam-y i-t*u i by intro i; ring,
    show ∀ i, lam-(y i-t*u i)=lam-y i+t*u i by intro i; ring]
  change ((lam+∑ i, B i)+(lam+∑ i, A i))/2-(lam+∑ i, C i) ≤ _
  linarith only [hsum]


end
end SpencerDiscrepancy.Dual
