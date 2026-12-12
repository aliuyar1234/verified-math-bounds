module

public import FEI
public import FEI.Headlines

/-! Public results for all five propositions of Challenge. The intermediate
comparison lemmas are retained below for independent reuse. -/
public section
noncomputable section
namespace FEI.Results

open Cube Real
variable {a : Cube}

theorem read_once_counterexamples (h : ℕ) :
    (full h).n = 2^h ∧ Tree (balanced h) ∧ 0 < I (balanced h) ∧
    (3/16 : ℝ) * h * I (balanced h) ≤ M (balanced h) := tree_family h

theorem weighted_counterexamples (d : ℕ) :
    (voters d).n = 2^(2*d+3) + 1 + d ∧ PositiveThreshold (voting d) ∧
    0 < I (voting d) ∧ (d:ℝ)/8 * I (voting d) ≤ M (voting d) := threshold_family d

theorem read_two_counterexamples (m : ℕ) (hm : 2 ≤ m) :
    (bit ⊗ᶜ data m ⊗ᶜ full (8*m+12)).n = 1 + (2*m + 2^(8*m+12)) ∧
    TwoBranches (repeated m) ∧ 0 < I (repeated m) ∧
    (3/2:ℝ)^m / 16 * I (repeated m) ≤ M (repeated m) := read_two_family m hm

theorem no_endpoint_constant :
    (∀ C : ℝ, ∃ (a : Cube) (f : Fn a), Tree f ∧ 0 < I f ∧ C * I f < M f) ∧
    (∀ C : ℝ, ∃ (a : Cube) (f : Fn a), PositiveThreshold f ∧ 0 < I f ∧ C * I f < M f) ∧
    (∀ C : ℝ, ∃ (a : Cube) (f : Fn a), TwoBranches f ∧ 0 < I f ∧ C * I f < M f) :=
  ⟨tree_unbounded,threshold_unbounded,read_two_unbounded⟩

theorem read_once_and_or {f : Fn a} (hf : Formula f) (p : Law a) :
    Hplus p f ≤ (2 + 4/log 2) * (D p f - V p f) ∧
    Hplus p f ≤ (35/4) * (D p f - V p f) :=
  ⟨read_once_sharp hf p, read_once_product hf p⟩

theorem nested_thresholds {f : Fn a} (hf : Chain f) (p : Law a) :
    PositiveThreshold f ∧ Hplus p f ≤ (35/4) * (D p f - V p f) ∧
    H f ≤ fairConstant * I f ∧ (0 < I f → H f < 4.88 * I f) :=
  chain_bounds hf p

/-- Every single weighted threshold, with signed real weights and any product law. -/
theorem weightedProduct : Single (@Threshold) (35/4) := threshold_bound

/-- Composition allows arbitrary fan-in and depth on disjoint inputs. -/
theorem weightedTree {f : Fn a} (hf : ReadOnceGates (@Threshold) f) (q : Law a) :
    Hplus q f ≤ 35/4 * (D q f - V q f) :=
  threshold_composition weightedProduct hf q

theorem ordinaryFair {f : Fn a} (hf : Threshold f) :
    H f ≤ fairConstant * I f ∧ (0 < I f → H f < 4.88 * I f) := by
  have h := ordinary_of_profile hf.profile
  exact ⟨h,fun hi => h.trans_lt (mul_lt_mul_of_pos_right fair_constant_bounds.2 hi)⟩

theorem correctedFair {f : Fn a} (hf : Threshold f) :
    FairRestrictions (15/2) f := hf.fair_restrictions

/-- The fair-restriction premise refers only to the given Boolean function. -/
theorem transfer {f : Fn a} {C : ℝ} (hf : Boolean f) (h : FairRestrictions C f) (q : Law a) :
    Hplus q f ≤ (max C (15/2) + 17/8) * (D q f - V q f) :=
  general_from_local hf h (general_estimates hf C) q

theorem weighted_trees_of_gate_bound (hg : Single (@Threshold) (35/4))
    {f : Fn a} (hf : ReadOnceGates (@Threshold) f) (p : Law a) :
    Hplus p f ≤ (35/4) * (D p f - V p f) := threshold_composition hg hf p

theorem fair_of_gap_profile {f : Fn a} (hg : GapProfile f) :
    H f ≤ fairConstant * I f ∧ (0 < I f → H f < 4.88 * I f) :=
  ⟨ordinary_of_profile hg, fun hi => (ordinary_of_profile hg).trans_lt
    (mul_lt_mul_of_pos_right fair_constant_bounds.2 hi)⟩

theorem transfer_with_estimates {f : Fn a} {C : ℝ} (hf : Boolean f)
    (hfair : FairRestrictions C f)
    (hl : LocalEstimates f (generalK (max C (15/2))) generalGamma) (q : Law a) :
    Hplus q f ≤ (max C (15/2) + 17/8) * (D q f - V q f) :=
  general_from_local hf hfair hl q

theorem regular_with_estimates {f : Fn a} (hf : Threshold f)
    (hg : ∀ r, GapProfile (restrict f r)) (hd : FairDrop f)
    (hl : LocalEstimates f regularK regularGamma) (q : Law a) :
    Hplus q f ≤ (35/4) * (D q f - V q f) :=
  regular_from_local hf.boolean hg hd hl q

end FEI.Results
