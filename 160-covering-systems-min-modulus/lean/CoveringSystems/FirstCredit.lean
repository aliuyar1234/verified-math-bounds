import CoveringSystems.ProfileCredit
import CoveringSystems.MomentBand

namespace CoveringSystems.Early
open DivisorModel PrimeStage

private theorem extend_more (p : Nat) (ds : List Nat) {a b : Nat} (h : a ≤ b) :
    (DivisorModel.extend p ds a).Sublist (DivisorModel.extend p ds b) := by
  induction b with
  | zero => obtain rfl : a=0 := by omega
            exact List.Sublist.refl _
  | succ b ih =>
    by_cases he : a=b+1
    · rw [he]; exact List.Sublist.refl _
    · exact (ih (by omega)).trans (List.sublist_append_left ..)

private theorem load_first (b : PrimeStage) {d : Nat} (h : 13225 ≤ d*b.prime) : b.u ≤ localLoad 13225 d b := by
  change _ ≤ Geometric.finite 13225 d b.prime b.u (b.depth+1)
  rw [Geometric.finite_step,ite_eq_left h]
  have hn : 0 ≤ Geometric.finite 13225 (d*b.prime) b.prime b.u b.depth := weight_nonneg _ _ (fun _ => Rat.pow_nonneg (Rat.le_of_lt b.u_pos))
  have := Rat.mul_nonneg (Rat.le_of_lt b.u_pos) hn; grind only

private def p31Charge := Fibre.charge prime31.δ (2/31)
private def bLower : Rat := (1/29)^3*p31Charge
private def aUpper : Rat := 1/(28*29^2)
private def saving29 : Rat := min ((Fibre.cap prime29.δ-Fibre.goodDensity prime29.δ aUpper)*bLower) ((prime29.δ-aUpper)*Fibre.cap prime29.δ)

private theorem charge_three (H : Nat) : p31Charge ≤
    scalarCost 13225 [resetDepth H prime31] (DivisorModel.extend 29 [1] 3) := by
  let c := resetDepth H prime31
  have ha := load_first c (d := 841) (by change 13225 ≤ 841*31; decide)
  have hb := load_first c (d := 24389) (by change 13225 ≤ 24389*31; decide)
  have hx := load_nonneg 13225 1 c
  have hy := load_nonneg 13225 29 c
  rw [scalar_single]
  apply hinge_mono c.delta_lt
  change 2/31 ≤ localLoad 13225 1 c+(localLoad 13225 29 c+(localLoad 13225 841 c+(localLoad 13225 24389 c+0)))
  have he : c.u=1/31 := by change (31 : Rat)⁻¹=1/31; decide +kernel
  rw [he] at ha hb; grind

private theorem zero31 (H : Nat) : scalarCost 13225 [resetDepth H prime31] [1]=0 := by
  let c := resetDepth H prime31
  have hw := Geometric.rough_load_le c (by change 29 ≤ 31; decide) (d := 1) (by decide)
  have hb : (Rough.column 31 1 : Rat)/(Rough.den 31 : Rat) ≤ prime31.δ := by decide +kernel
  rw [scalar_single]
  change Fibre.charge c.δ (localLoad 13225 1 c+0)=0
  have h : localLoad 13225 1 c ≤ c.δ := Rat.le_trans hw hb
  rw [Rat.add_zero,Fibre.charge,ite_eq_left h]

private theorem response_lower {H : Nat} (hh : 2 ≤ H) :
    let b := resetDepth H prime29
    let c := resetDepth H prime31
    bLower ≤ b.u*(mass (Exponent.positiveLaw b.u H)
      (fun v => scalarCost 13225 [c] (DivisorModel.extend 29 [1] v))-scalarCost 13225 [c] [1]) := by
  let b := resetDepth H prime29
  let c := resetDepth H prime31
  have hp (v : Nat) : flag (decide (3 ≤ v))*p31Charge ≤ scalarCost 13225 [c] (DivisorModel.extend 29 [1] v) := by
    by_cases hv : 3 ≤ v
    · simp only [decide_eq_true hv,flag,ite_true,Rat.one_mul]
      exact Rat.le_trans (charge_three H) (scalar_mono 13225 [c] (extend_more _ _ hv))
    · simp only [decide_eq_false hv,flag,Bool.false_eq_true,ite_false,Rat.zero_mul]
      rw [scalar_single]; unfold priced Fibre.charge; split
      · exact Rat.le_refl
      · apply Rat.mul_nonneg _ (Rat.le_of_lt (Fibre.cap_pos c.delta_lt)); grind only
  have ht := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one H) hp
  rw [mass_mul_right,Exponent.positiveLaw_tail (e := 2) _ hh] at ht
  have h := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt b.u_pos)
  dsimp only
  rw [zero31]
  have he : b.u=1/29 := by change (29 : Rat)⁻¹=1/29; decide +kernel
  change bLower ≤ b.u*(_-0)
  unfold bLower
  rw [← he]; grind only

private theorem node29 {H : Nat} (hh : 2 ≤ H) :
    saving29 ≤ saving 13225 [resetDepth H prime29,resetDepth H prime31] [1] := by
  let b := resetDepth H prime29
  let c := resetDepth H prime31
  have hl := Geometric.rough_load_le b (by change 29 ≤ 29; decide) (d := 1) (by decide)
  have he : (Rough.column 29 1 : Rat)/(Rough.den 29 : Rat) = aUpper := by decide +kernel
  change localLoad 13225 1 b ≤ (Rough.column 29 1 : Rat)/(Rough.den 29 : Rat) at hl
  rw [he] at hl
  apply local_credit 13225 b [c] [1] (B := bLower) (a := aUpper)
  · simpa [Rat.add_zero] using hl
  · change aUpper ≤ prime29.δ; decide +kernel
  · decide +kernel
  · exact response_lower hh

/-- A nonzero part of the saving in the complete scheduled calculation. Only
the empty early profile and the prime-29 exponents at least three are used. -/
theorem first_profile_credit {N H : Nat} (hn : 31 ≤ N) (hh : 2 ≤ H) :
    69450119 ≤ saving 13225 (R4.finiteStages N H) [1]*2^54 := by
  let pre := initial.map (resetDepth H)
  let pair := [resetDepth H prime29,resetDepth H prime31]
  have hw : (pre.map zeroWeight).prod = (initial.map zeroWeight).prod := by rfl
  have hpos : 0 ≤ (initial.map zeroWeight).prod := by decide +kernel
  have hloc := Rat.mul_le_mul_of_nonneg_left (node29 hh) hpos
  have hfront := prefix_zero_continuation 13225 pre pair [1]
  rw [hw] at hfront
  have hcut := credit_persists 13225 (R4.finiteStages 31 H) (R4.between 31 N H) [1]
  rw [← R4.split_prefix hn H] at hcut
  have he : R4.finiteStages 31 H=pre++pair := by rfl
  rw [he] at hcut
  have hall := Rat.le_trans hloc (Rat.le_trans hfront hcut)
  have hn' : 69450119 ≤ (initial.map zeroWeight).prod*saving29*2^54 := by decide +kernel
  exact Rat.le_trans hn' (Rat.mul_le_mul_of_nonneg_right hall (by decide +kernel))

end CoveringSystems.Early
