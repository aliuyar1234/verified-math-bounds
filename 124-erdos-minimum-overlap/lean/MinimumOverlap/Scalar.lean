import Mathlib.Tactic

namespace MinimumOverlap.Certificate

structure Strip where
  lo : ℚ
  hi : ℚ
  bound : ℚ

structure ScalarConstants where
  base : ℚ
  alpha : ℚ
  varianceCap : ℚ
  bessel : ℚ
  spin : ℚ
  target : ℚ

def covered (start : ℚ) (strips : List Strip) (test : Strip → Bool) : Bool :=
  match strips with
  | [] => decide (start = 1)
  | r :: rs => decide (start = r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 1) &&
      test r && covered r.hi rs test

theorem covered_sound {start : ℚ} {strips : List Strip} {test : Strip → Bool}
    (hc : covered start strips test = true) (hs : start < 1)
    {x : ℝ} (hx : (start : ℝ) ≤ x) (h1 : x ≤ 1) :
    ∃ r ∈ strips, (r.lo : ℝ) ≤ x ∧ x ≤ r.hi ∧ test r = true := by
  induction strips generalizing start with
  | nil =>
    simp [covered] at hc
    exact (ne_of_lt hs hc).elim
  | cons r rs ih =>
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨he,hpos,hr⟩,ht⟩,hrest⟩ := hc
    subst start
    by_cases h : x ≤ (r.hi : ℝ)
    · exact ⟨r, List.mem_cons_self, hx, h, ht⟩
    · have hlt : r.hi < 1 := by exact_mod_cast (lt_of_lt_of_le (lt_of_not_ge h) h1)
      obtain ⟨p,hp,hm⟩ := ih hrest hlt (le_of_lt (lt_of_not_ge h))
      exact ⟨p, List.mem_cons_of_mem _ hp, hm⟩

def variancePoly (c : ScalarConstants) (z : ℚ) : ℚ :=
  c.varianceCap - 500*c.bessel + 500*c.bessel*z - z*z/750000

def gainFloor (c : ScalarConstants) (r : Strip) : ℚ :=
  max 0 (min (variancePoly c (2*r.lo*c.target))
    (variancePoly c (2*r.hi*c.target + 1/750)))

def centralCheck (c : ScalarConstants) (r : Strip) : Bool :=
  decide (0 < c.base + c.alpha*gainFloor c r/4 +
    c.spin * (500-1/3-1000*r.hi*c.target) - c.target*r.bound)

private theorem quadratic_floor (V b l x u : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    let q := fun z => V-500*b+500*b*z-z*z/750000
    min (q l) (q u) ≤ q x := by
  dsimp only
  by_cases hv : x ≤ 187500000*b
  · apply (min_le_left _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 375000000*b-l-x by linarith)]
  · apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+x-375000000*b by linarith)]

/-- An accepted row certifies a strict contradiction throughout its real interval,
including both endpoints. The row supplies the linear-program upper coefficient. -/
theorem central_margin (c : ScalarConstants) (r : Strip)
    (ht : 0 ≤ c.target) (ha : 0 ≤ c.alpha) (hγ : 0 ≤ c.spin)
    (hr : centralCheck c r = true)
    (x z G : ℝ) (hl : (r.lo : ℝ) ≤ x) (hu : x ≤ r.hi)
    (hzlo : 2*x*c.target ≤ z) (hzhi : z ≤ 2*x*c.target + 1/750)
    (hG0 : 0 ≤ G)
    (hG : (c.varianceCap : ℝ) - 500*c.bessel + 500*c.bessel*z - z*z/750000 ≤ G) :
    0 < (c.base : ℝ) + c.alpha*G/4 +
      c.spin * (500-1/3-1000*x*c.target) - c.target*r.bound := by
  have ht' : 0 ≤ (c.target : ℝ) := by exact_mod_cast ht
  have ha' : 0 ≤ (c.alpha : ℝ) := by exact_mod_cast ha
  have hg' : 0 ≤ (c.spin : ℝ) := by exact_mod_cast hγ
  have hx1 := mul_le_mul_of_nonneg_right hl ht'
  have hx2 := mul_le_mul_of_nonneg_right hu ht'
  have hfloor : (gainFloor c r : ℝ) ≤ G := by
    unfold gainFloor variancePoly
    push_cast
    apply max_le hG0
    apply le_trans _ hG
    apply quadratic_floor <;> linarith
  have hraw := of_decide_eq_true hr
  have hraw' : (0 : ℝ) < ((c.base + c.alpha * gainFloor c r / 4 +
      c.spin * (500-1/3-1000*r.hi*c.target) - c.target*r.bound : ℚ) : ℝ) := by
    exact_mod_cast hraw
  push_cast at hraw'
  have hGa := mul_le_mul_of_nonneg_left hfloor ha'
  have hspin := mul_le_mul_of_nonneg_left hx2 hg'
  linarith only [hraw', hGa, hspin]

end MinimumOverlap.Certificate
