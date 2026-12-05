import DiffBases.CreditSoundness
import DiffBases.LeafBounds
import DiffBases.MassCaps

open Real

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
private theorem strict_d : StrictMono decode := by
  intro a b h; unfold decode unit; exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

def spreadValue (i : Inputs) (box : Box) : ℤ :=
  max 0 (max (mul box.xl (unit/2-mulUp (2*i.curvature) (mulUp i.radius i.radius)))
    (min (credit i box.xl) (credit i box.xh)))

def innerCredit (i : Inputs) (box : Box) (a : ℤ) : ℤ :=
  max 0 (mul (mul a a) (spreadValue i box)-mulUp (i.upper-box.ph) (arc i i.radius))

theorem inner_credit_sound {i : Inputs} {b : Box} {a : ℤ} {A v x : ℝ} (ha : 0 ≤ a)
    (hA : decode a ≤ A)
    (hxl : 0 ≤ b.xl) (hx : x ∈ Set.Icc (decode b.xl) (decode b.xh))
    (hK : 0 ≤ i.curvature) (hR : 0 ≤ 1/2-2*decode i.curvature*(decode i.radius)^2)
    (hv : (decode i.radius)^2*x=v) :
    decode (innerCredit i b a) ≤ max 0 (A^2*max 0 (max (x/2) (2*x-4*x*sqrt x-x^2)-2*decode i.curvature*v)-
      (decode i.upper-decode b.ph)*decode (arc i i.radius)) := by
  have hh := spread_sound i b hxl hx hK hR
  change decode (spreadValue i b) ≤ _ at hh
  rw [show 2*decode i.curvature*(decode i.radius)^2*x=2*decode i.curvature*v by rw [← hv]; ring] at hh
  have ha' := (decoded_nonneg_iff _).mpr ha
  have hj : decode (mul a a) ≤ A^2 := (by simpa only [sq] using mul_sound a a : decode (mul a a) ≤ (decode a)^2).trans
    (pow_le_pow_left₀ ha' hA 2)
  have ss : 0 ≤ decode (spreadValue i b) := (decoded_nonneg_iff _).mpr (le_max_left _ _)
  have hN := (mul_sound (mul a a) (spreadValue i b)).trans (mul_le_mul hj hh ss (sq_nonneg _))
  have hsub := mulUp_sound (i.upper-b.ph) (arc i i.radius)
  rw [fixed_sub] at hsub
  unfold innerCredit
  rw [monotone_d.map_max,fixed_sub,show decode 0=0 by norm_num [decode]]
  exact max_le_max_left 0 (sub_le_sub hN hsub)

/-- The affine crossing and the concentric cap can be rounded independently.
The same crossing is valid for both of the baseline choices. -/
theorem single_rhs_sound (upper ph k V cap base charge : ℤ) {I nearMass : ℝ}
    (hnearMass : nearMass ≤ decode cap) (hbase : 0 ≤ base) (hℓ : base ≤ ph) (hk : upper < k)
    (hden : 0 < k+ph-upper)
    (h1 : I ≤ decode upper*nearMass-decode k*(nearMass-decode upper)+decode base*(1-nearMass))
    (h2 : I ≤ decode ph*nearMass-decode V+decode base*(1-nearMass)) :
    let cross := divUp (mulUp k upper+V) (k+ph-upper)
    let near := min cap cross
    I+decode charge ≤ decode (base+mulUp (ph-base) near+charge-V) := by
  let den := k+ph-upper
  have hd : 0 < decode den := (decoded_pos_iff _).mpr hden
  have he : decode den=decode k+decode ph-decode upper := by unfold den; rw [fixed_sub,fixed_add]
  have hcross := ((div_le_div_of_nonneg_right (add_le_add (mulUp_sound k upper) (le_refl (decode V))) hd.le).trans
    (by simpa only [fixed_add] using divUp_sound (mulUp k upper+V) den hden))
  rw [he] at hcross
  have H := inner_window_cap hnearMass (monotone_d hℓ) (strict_d hk) ((decoded_nonneg_iff _).mpr hbase) (he ▸ hd) h1 h2
  have ho := mul_le_mul_of_nonneg_left (min_le_min (le_refl (decode cap)) hcross) (sub_nonneg.mpr (monotone_d hℓ))
  have hN := mulUp_sound (ph-base) (min cap (divUp (mulUp k upper+V) den))
  simp only [fixed_sub,monotone_d.map_min] at hN
  dsimp only
  rw [fixed_sub,fixed_add,fixed_add]
  change I+decode charge ≤ decode base+decode (mulUp (ph-base) (min cap (divUp (mulUp k upper+V) den)))+decode charge-decode V
  linarith

end DiffBases.Certificate
