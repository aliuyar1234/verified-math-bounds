import AmbidextrousSofa.Tent

namespace AmbidextrousSofa.Ordered
open Set

noncomputable def risePrimitive (t b x : ℝ) : ℝ := t*x^2/2-b*x
noncomputable def fallPrimitive (n c x : ℝ) : ℝ := (n-c)*x-n*x^2/2
noncomputable def peakEnergy (t n b c x : ℝ) : ℝ := risePrimitive t b x-fallPrimitive n c x
noncomputable def cutEnergy (n t c b x : ℝ) : ℝ := fallPrimitive n c x-risePrimitive t b x

theorem arm_decomposition (t n b c l r p : ℝ) :
    armIntegral t n b c l r p = peakEnergy t n b c p + fallPrimitive n c r - risePrimitive t b l := by
  unfold armIntegral peakEnergy fallPrimitive risePrimitive
  ring

/-- An old peak clamped on the whole interval gives a quadratic lower bound
for any new peak. This holds when the old peak coincides with an endpoint. -/
theorem peak_perturbation {t n b c B C l r p : ℝ} (hk : 0 < t+n) (hp : p ∈ Icc l r) :
    let q := clippedPeak t n B C l r
    peakEnergy t n b c q - ((b-B)-(c-C))^2/(2*(t+n)) ≤ peakEnergy t n b c p := by
  dsimp only
  have hh := fixedSegment_support (b:=b) (c:=c) (B:=B) (C:=C) hk hp
  dsimp only at hh
  unfold peakEnergy fallPrimitive risePrimitive armIntegral at *
  linarith only [hh]

/-- At the equality of the falling arm of the old label and the rising arm
of the next label, the cut moves by a linear function of the perturbation.
The resulting quadratic term is positive. -/
theorem free_cut_perturbation {n t c b C B x : ℝ} (hk : 0 < n+t)
    (switch : n*(1-x)-C = t*x-B) :
    let d := ((b-B)-(c-C))/(n+t)
    cutEnergy n t c b (x+d) = cutEnergy n t c b x + ((b-B)-(c-C))^2/(2*(n+t)) := by
  let d := ((b-B)-(c-C))/(n+t)
  change cutEnergy n t c b (x+d) = _
  have hx : n-c+b-(n+t)*x = (b-B)-(c-C) := by linarith only [switch]
  calc
    _ = cutEnergy n t c b x + (n-c+b-(n+t)*x)*d-(n+t)*d^2/2 := by
      unfold cutEnergy fallPrimitive risePrimitive
      ring
    _ = _ := by
      rw [hx]
      dsimp [d]
      field_simp
      ring

/-- Route a peak through several consecutive edges, with no assumption that
the intercept increments have a common sign. -/
structure PathEdge where
  length : ℝ
  change : ℝ

def pathLength : List PathEdge → ℝ
  | [] => 0
  | e::es => e.length + pathLength es

def pathChange : List PathEdge → ℝ
  | [] => 0
  | e::es => e.change + pathChange es

noncomputable def pathEnergy : List PathEdge → ℝ
  | [] => 0
  | e::es => e.change^2/e.length + pathEnergy es

private theorem pathLength_pos {es : List PathEdge} (hne : es ≠ [])
    (h : ∀ e ∈ es, 0 < e.length) : 0 < pathLength es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    cases es with
    | nil => simpa [pathLength] using h e (by simp)
    | cons f fs =>
      exact add_pos (h e (by simp)) (ih (by simp) (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem route_peak {es : List PathEdge} (h : ∀ e ∈ es, 0 < e.length) :
    (pathChange es)^2/pathLength es ≤ pathEnergy es := by
  induction es with
  | nil => simp [pathChange,pathLength,pathEnergy]
  | cons e es ih =>
    have hp := h e (by simp)
    have ht (f) (hf : f ∈ es) := h f (List.mem_cons_of_mem _ hf)
    cases es with
    | nil => simp [pathChange,pathLength,pathEnergy]
    | cons f fs =>
      exact (two_edge_energy hp (pathLength_pos (by simp) ht)).trans
        (add_le_add le_rfl (ih ht))

end AmbidextrousSofa.Ordered
