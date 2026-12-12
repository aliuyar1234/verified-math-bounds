module

public import Track175.CutGeometry
public import Track175.TriangleData

@[expose] public section

/-! Conditional Boolean inequalities. The law below records only the
marginals for four translated sites. No independence of the events is
assumed. -/
noncomputable section
namespace Track175.Triangle
open MeasureTheory
set_option maxHeartbeats 1500000

theorem realized_cuts : ∀ c ∈ cuts, Realized c :=
  fun c hc => realize (List.all_eq_true.mp cut_geometry.2 c hc)

def upperCondition (F : ℕ → ℝ) (T : Key → ℝ) :=
  ∀ a b c : ℕ, routed T a b c ≤ F a ∧ routed T a b c ≤ F b ∧ routed T a b c ≤ F c

theorem upper_bounds {F : ℕ → ℝ} {T : Key → ℝ} (h : upperCondition F T) :
    ∀ u ∈ uppers, routed T u.a u.b u.c ≤ F u.d := by
  intro u hu
  have he := List.all_eq_true.mp upper_geometry.2 u hu
  rw [upperOK, decide_eq_true_eq] at he
  obtain ⟨ha,hb,hc⟩ := h u.a u.b u.c
  rcases he with he|he|he <;> rw [he] <;> assumption

def flag (b : Bool) : ℝ := if b then 1 else 0
def quad (a b c : ℝ) := a - a*b - a*c + b*c

theorem quad_nonneg (a b c : Bool) : 0 ≤ quad (flag a) (flag b) (flag c) := by
  cases a <;> cases b <;> cases c <;> norm_num [quad,flag]

structure Sites where
  center : Bool
  u : Bool
  v : Bool
  w : Bool

def Sites.test (s : Sites) (outside : Bool) :=
  (if outside then 1 - flag s.center else flag s.center) *
    quad (flag s.u) (flag s.v) (flag s.w)

theorem Sites.nonneg (s : Sites) (outside : Bool) : 0 ≤ s.test outside := by
  unfold Sites.test
  exact mul_nonneg (by cases outside <;> cases h : s.center <;> norm_num [flag]) (quad_nonneg _ _ _)

/-- Weights are scaled by the reciprocal of the occupation probability.
The four sites in order are the pole and the three endpoints. -/
structure Law (F : ℕ → ℝ) (T : Key → ℝ) (c : Cut) where
  avg : (Sites → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f, (∀ s, 0 ≤ f s) → 0 ≤ avg f
  first : avg (fun s => flag s.u) = 1
  pole : avg (fun s => flag s.center * flag s.u) = F c.a
  uv : avg (fun s => flag s.u * flag s.v) = F c.v
  uw : avg (fun s => flag s.u * flag s.w) = F c.w
  vw : avg (fun s => flag s.v * flag s.w) = F c.z
  puv : avg (fun s => flag s.center * (flag s.u * flag s.v)) = routed T c.a c.b c.v
  puw : avg (fun s => flag s.center * (flag s.u * flag s.w)) = routed T c.a c.c c.w
  pvw : avg (fun s => flag s.center * (flag s.v * flag s.w)) = routed T c.b c.c c.z

theorem Law.holds {F : ℕ → ℝ} {T : Key → ℝ} {c : Cut} (h : Law F T c) :
    Cut.Holds F T c := by
  let a : Sites → ℝ := fun s => flag s.u
  let b : Sites → ℝ := fun s => flag s.v
  let d : Sites → ℝ := fun s => flag s.w
  let p : Sites → ℝ := fun s => flag s.center
  let q := a - a*b - a*d + b*d
  have hq : h.avg q = 1 - F c.v - F c.w + F c.z := by
    unfold q
    rw [map_add,map_sub,map_sub]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) h.first h.uv) h.uw) h.vw
  have hp : h.avg (p*q) = cutExpr F T c := by
    unfold q
    rw [mul_add,mul_sub,mul_sub,map_add,map_sub,map_sub]
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) h.pole h.puv) h.puw) h.pvw
  unfold Cut.Holds
  rw [← hq, ← hp]
  cases ho : c.outside with
  | false => exact h.pos _ (fun s => s.nonneg false)
  | true =>
    have he : 0 ≤ h.avg (q - p*q) := h.pos _ (fun s => by
      change 0 ≤ q s - p s*q s
      rw [← one_sub_mul]
      exact s.nonneg true)
    rw [map_sub] at he
    exact sub_nonneg.mp he

theorem cost_from_sites {F : ℕ → ℝ} {T : Key → ℝ} (hn : ∀ k, 0 ≤ T k)
    (hu : upperCondition F T)
    (hs : ∀ c, Realized c → Nonempty (Law F T c)) :
    value T links ≤ (uppers.map (upperScalar F)).sum + (cuts.map (cutScalar F)).sum := by
  refine triple_cost hn (upper_bounds hu) ?_
  intro c hc
  obtain ⟨h⟩ := hs c (realized_cuts c hc)
  exact h.holds

end Track175.Triangle
