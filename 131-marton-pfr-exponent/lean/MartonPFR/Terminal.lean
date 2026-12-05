import MartonPFR.Certificates.Klstep28
import Mathlib.Tactic

namespace MartonPFR

noncomputable def klExponent : ℝ := 249880397 / 62500000

noncomputable def coveringExponent : ℝ := 312380397 / 62500000

theorem klExponent_lt_four : klExponent < 4 := by norm_num [klExponent]

theorem coveringExponent_lt_five : coveringExponent < 5 := by norm_num [coveringExponent]

theorem coveringExponent_eq : coveringExponent = klExponent + 1 := by
  norm_num [coveringExponent, klExponent]

namespace Certificate.Klstep28

set_option maxRecDepth 8192

def numerator : Nat := 60132684714742455650882399329939124101659703562822876865606619344549116479922384629743227124697576657130566477229947100590357908667496224793196616363986524857542132549017342681395343091177830475903098888011941569340866592052249016666868160288822130313466339869170002205484756331588849366355763942004587951320368913758108837324485247016131801380394077853064761572533062902608446448205151496320862114002782156014015162609

def denominator : Nat := 15040366673940686789379790388245483194711727792206402541770871701823114866942298997626811379107663889003973956776738153119498740648268838391307721395552192254900946314677509389890091057918600853341591586657345053618314748564433747116297981611550248988344755156256031139940802157424252100887394840397445739353156526947177497280367662048429977476366939802539005811854510736524196947388898949255978193682940830987066125000

local instance : NeZero columns.size := ⟨by decide +kernel⟩

private theorem targetColumn : ∀ j : Fin columns.size,
    coefficient 0 columns[j] =
      (if j = 0 then (denominator : Int) else 0) -
      (if j = 1 then (numerator : Int) else 0) := by
  set_option maxRecDepth 8192 in
  decide +kernel

/-- Coordinate zero is the KL objective and coordinate one the self distance in
the terminal diagram. The premise states each integer row on the supplied values. -/
theorem terminal_bound (x : Fin columns.size → ℝ) (hd : 0 ≤ x 1)
    (h : ∀ i, 0 < i → i < weights.size → 0 ≤ evaluate columns x i) :
    x 0 ≤ klExponent * x 1 := by
  have H := nonpositive x h
  have hu : evaluate columns x 0 =
      (denominator : ℝ) * x 0 - (numerator : ℝ) * x 1 := by
    unfold evaluate
    have split (j : Fin columns.size) :
        (coefficient 0 columns[j] : ℝ) * x j =
        (if j = 0 then (denominator : ℝ) * x j else 0) -
        (if j = 1 then (numerator : ℝ) * x j else 0) := by
      have term (p : Prop) [Decidable p] (k : Nat) :
          ((if p then (k : Int) else 0 : Int) : ℝ) * x j = if p then k * x j else 0 := by
        by_cases hp : p <;> simp [hp]
      rw [targetColumn, Int.cast_sub, sub_mul, term, term]
    simp_rw [split, Finset.sum_sub_distrib]
    simp
  rw [hu, sub_nonpos] at H
  have hp : (0 : ℝ) < denominator := by norm_num [denominator]
  have hr : (numerator : ℝ) / denominator ≤ klExponent := by
    norm_num [numerator, denominator, klExponent]
  calc
    x 0 ≤ (numerator / (denominator : ℝ)) * x 1 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
      exact H
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hd

end Certificate.Klstep28
end MartonPFR
