import CoveringSystems.PrefixStats
import CoveringSystems.FirstMoment

namespace CoveringSystems.R4
open DivisorModel

theorem ceil_mul (a d : Nat) (hd : 0 < d) : a ≤ ((a+d-1)/d)*d := by
  have h := Nat.mod_add_div (a+d-1) d
  have hr := Nat.mod_lt (a+d-1) hd
  rw [Nat.mul_comm d] at h; omega

private theorem cap_scale {b : PrimeStage} {p H : Nat} (h : Schedule.entry H caps p = some b) :
    b.prime = p ∧ (10000 - ((caps p).val : Rat))*Fibre.cap b.δ=10000 := by
  unfold Schedule.entry at h
  split at h
  · cases h; refine ⟨rfl,?_⟩
    have val := (caps p).isLt
    have hl := Rat.natCast_le_natCast.mpr (Nat.le_of_lt_succ val)
    have h' : ((caps p).val : Rat)/10000 < 1 := by grind
    have he := Fibre.cap_cancel h'; grind only
  · contradiction

private theorem rate_identities {b : PrimeStage} {p H : Nat} (h : Schedule.entry H caps p = some b) :
    let t := p-1
    let v := 10000-(caps p).val
    let d := v*t
    let d3 := d*t^2
    (d : Rat)*firstFactor b = ((d+10000 : Nat) : Rat) ∧
      (d3 : Rat)*momentFactor b ≤ ((d3+10000*(7*t^2+12*t+6) : Nat) : Rat) := by
  obtain ⟨hp,hc⟩ := cap_scale h
  have hp0 := b.oneLt
  have ha := (caps p).isLt
  have ht : (((p-1 : Nat) : Rat)+1)=(p : Rat) := by
    simpa using congrArg (fun z : Nat => (z : Rat)) (show p-1+1=p by omega)
  have hv : (((10000-(caps p).val : Nat) : Rat)+((caps p).val : Rat))=10000 := by
    simpa using congrArg (fun z : Nat => (z : Rat)) (show 10000-(caps p).val+(caps p).val=10000 by omega)
  let t : Rat := ((p-1 : Nat) : Rat)
  let v : Rat := ((10000-(caps p).val : Nat) : Rat)
  have tpos : 0 < t := Rat.natCast_pos.mpr (by omega)
  have vpos : 0 < v := Rat.natCast_pos.mpr (by omega)
  have tcan : t*inverseGap b=1 := by
    have he : t=(b.prime : Rat)-1 := by rw [hp]; dsimp [t]; grind only
    rw [he]; exact Rat.mul_inv_cancel _ (by grind)
  have vcan : v*Fibre.cap b.δ=10000 := by dsimp [v]; grind only
  have hM := Rat.mul_le_mul_of_nonneg_left (momentFactor_bound b) (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt vpos) (Rat.le_of_lt tpos)) (Rat.pow_nonneg (n := 2) (Rat.le_of_lt tpos)))
  dsimp only
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_pow,Rat.natCast_ofNat]
  change v*t*firstFactor b = v*t+10000 ∧ v*t*t^2*momentFactor b ≤ v*t*t^2+10000*(7*t^2+12*t+6)
  constructor
  · unfold firstFactor; grind only
  · have h1 := congrArg (fun x : Rat => x*x) tcan
    have h2 := congrArg (fun x : Rat => x*x*x) tcan
    have hh : v*t*t^2*(1+Fibre.cap b.δ*(7*inverseGap b+12*(inverseGap b)^2+6*(inverseGap b)^3)) =
        v*t*t^2+10000*(7*t^2+12*t+6) := by
      calc
        _ = v*t*t^2 + (v*Fibre.cap b.δ)*(7*t^2*(t*inverseGap b)+12*t*(t*inverseGap b)^2+6*(t*inverseGap b)^3) := by grind only
        _ = _ := by rw [vcan,tcan]; grind only
    rw [hh] at hM; exact hM

/-- Meaning of a single upward-rounded prefix-moment certificate entry. -/
theorem advance_sound {p H : Nat} {b : PrimeStage} (entry : Schedule.entry H caps p = some b) (yes : listed p)
    (s : Stats) : (s.mean : Rat)*firstFactor b ≤ ((advance s p).mean : Rat) ∧
      (s.third : Rat)*momentFactor b ≤ ((advance s p).third : Rat) := by
  have ⟨h1,h3⟩ := rate_identities entry
  let t := p-1; let v := 10000-(caps p).val; let d := v*t; let d3 := d*t^2
  have hp := (cap_scale entry).1; have := b.oneLt; have := (caps p).isLt
  have hd : 0 < d := Nat.mul_pos (by dsimp [v]; omega) (by dsimp [t]; omega)
  have hd3 := Nat.mul_pos hd (Nat.pow_pos (n := 2) (by dsimp [t]; omega : 0 < t))
  have hc := ceil_mul (s.mean*(d+10000)) d hd
  have hc3 := ceil_mul (s.third*10000*(7*t^2+12*t+6)) d3 hd3
  change (d : Rat)*firstFactor b = ((d+10000 : Nat) : Rat) at h1
  change (d3 : Rat)*momentFactor b ≤ ((d3+10000*(7*t^2+12*t+6) : Nat) : Rat) at h3
  let n1 := (advance s p).mean; let n3 := (advance s p).third
  have hn1 : s.mean*(d+10000) ≤ n1*d := by simpa [n1,advance,yes,d,t,v] using hc
  have hn3 : s.third*(d3+10000*(7*t^2+12*t+6)) ≤ n3*d3 := by
    have hn : n3 = s.third+(s.third*10000*(7*t^2+12*t+6)+d3-1)/d3 := by simp [n3,advance,yes,d3,d,t,v]
    rw [hn]
    rw [Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add_left
    simpa only [Nat.mul_assoc] using hc3
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ (Rat.natCast_pos.mpr hd)
    have hr := Rat.natCast_le_natCast.mpr hn1
    simp only [Rat.natCast_mul] at hr; change _ ≤ (n1 : Rat)*(d : Rat)
    calc
      _ = (s.mean : Rat)*((d : Rat)*firstFactor b) := by grind only
      _ ≤ _ := h1 ▸ hr
  · apply Rat.le_of_mul_le_mul_right (c := (d3 : Rat)) _ (Rat.natCast_pos.mpr hd3)
    have hr := Rat.natCast_le_natCast.mpr hn3
    rw [Rat.natCast_mul,Rat.natCast_mul] at hr
    have h := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := s.third))
    change _ ≤ (n3 : Rat)*(d3 : Rat); grind only

end CoveringSystems.R4
