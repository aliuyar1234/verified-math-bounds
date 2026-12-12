module

public import FEI.PairEntropy
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A one-sided maximum principle for simultaneous restrictions (§7).
Time runs from the fair law at zero to the requested product law. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset Cube Real Filter Set
open scoped Classical Topology
variable {a : Cube}

@[reducible] def Pins : Cube → Type
  | unit => Unit
  | bit => Option Bool
  | pair a b => Pins a × Pins b

instance finPins : (a : Cube) → Fintype (Pins a)
  | unit => inferInstanceAs (Fintype Unit)
  | bit => inferInstanceAs (Fintype (Option Bool))
  | pair a b => @instFintypeProd _ _ (finPins a) (finPins b)

def free : (a : Cube) → Pins a → ℕ
  | unit, _ => 0
  | bit, none => 1
  | bit, some _ => 0
  | pair a b, (s,t) => free a s + free b t

def pin : (a : Cube) → Pins a → a.X → a.X
  | unit, _, x => x
  | bit, none, x => x
  | bit, some v, _ => v
  | pair a b, (s,t), (x,y) => (pin a s x, pin b t y)

def noPins : (a : Cube) → Pins a
  | unit => ()
  | bit => none
  | pair a b => (noPins a,noPins b)

def restrict (f : Fn a) (r : Pins a) : Fn a := f ∘ pin a r

theorem restrict_none (f : Fn a) : restrict f (noPins a) = f := by
  have he (c : Cube) (x : c.X) : pin c (noPins c) x = x := by
    induction c with
    | unit => rfl
    | bit => rfl
    | pair l r hl hr => obtain ⟨x,y⟩ := x; simp [pin,noPins,hl,hr]
  funext x
  simp [restrict,he]

theorem Boolean.restrict {f : Fn a} (hf : Boolean f) (r : Pins a) :
    Boolean (FEI.restrict f r) := fun x => hf (pin a r x)

def FairRestrictions (C : ℝ) (f : Fn a) :=
  ∀ r : Pins a, Bound C (fair a) (restrict f r)

def interval := Set.Icc (0:ℝ) (log 2)
def interiorTime := Set.Ioc (0:ℝ) (log 2)

private theorem max_left {Z : ℝ → ℝ} {t d : ℝ} (ht : t ∈ interiorTime)
    (hm : ∀ s ∈ interval, Z s ≤ Z t) (hd : HasDerivWithinAt Z d (Set.Iio t) t) :
    0 ≤ d := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Set.Iio t from lt_irrefl t)).mp hd
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
    with s hs h₀
  have hs' : s < t := hs
  have hle := hm s ⟨le_of_lt h₀,hs'.le.trans ht.2⟩
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hs'.le)

/-- A positive value must have a sufficiently small left derivative.
This handles switch times of a piecewise smooth path directly. -/
theorem comparison {Y : ℝ → ℝ} (h₀ : Y 0 ≤ 0) (hc : ContinuousOn Y interval)
    (hd : ∀ t ∈ interiorTime, 0 < Y t →
      ∃ d, HasDerivWithinAt Y d (Set.Iio t) t ∧ d ≤ Y t) :
    ∀ t ∈ interval, Y t ≤ 0 := by
  let Z := fun t => exp (-2*t) * Y t
  have hz : ContinuousOn Z interval := by
    apply ContinuousOn.mul _ hc
    exact (continuous_const.mul continuous_id).rexp.continuousOn
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h₂.le) hz
  intro s hs
  by_contra! h
  have hpos : 0 < Z t := (mul_pos (exp_pos _) h).trans_le (hm hs)
  have hy : 0 < Y t := pos_of_mul_pos_right hpos (exp_pos _).le
  have ht' : 0 < t := lt_of_le_of_ne ht.1 fun he => (not_lt.mpr h₀) (he.symm ▸ hy)
  obtain ⟨d,hder,hb⟩ := hd t ⟨ht',ht.2⟩ hy
  have he := ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp
  have hmax := max_left (Z := Z) ⟨ht',ht.2⟩ (fun _ hx => hm hx)
    (he.hasDerivWithinAt.mul hder)
  nlinarith only [hmax,mul_le_mul_of_nonneg_left hb (exp_pos (-2*t)).le,
    mul_pos (exp_pos (-2*t)) hy]

/-- At each restriction it suffices to check a local loss inequality.
The induction hypothesis covers every state with fewer free bits. -/
theorem restriction_comparison (Y : Pins a → ℝ → ℝ)
    (h₀ : ∀ r, Y r 0 ≤ 0) (hc : ∀ r, ContinuousOn (Y r) interval)
    (hd : ∀ r t, t ∈ interiorTime → 0 < Y r t →
      (∀ s, free a s < free a r → Y s t ≤ 0) →
      ∃ d, HasDerivWithinAt (Y r) d (Set.Iio t) t ∧ d ≤ Y r t) :
    ∀ r t, t ∈ interval → Y r t ≤ 0 := by
  intro r
  induction r using (measure (free a)).wf.induction with
  | h r ih =>
    refine comparison (h₀ r) (hc r) ?_
    intro t ht hp
    exact hd r t ht hp fun s hs => ih s hs t ⟨ht.1.le,ht.2⟩

end FEI
