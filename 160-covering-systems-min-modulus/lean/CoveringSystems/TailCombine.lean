import CoveringSystems.Unrestricted

namespace CoveringSystems.DivisorModel
open PrimeStage

def cubicReserve : List PrimeStage → Rat
  | [] => 0
  | b::bs => (32/27 : Rat)*(inverseGap b)^3 + momentFactor b * cubicReserve bs

theorem factor_nonneg (b : PrimeStage) : 0 ≤ momentFactor b := by
  have h := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
    (f := fun _ => 0) (g := fun n => (1+(n : Rat))^3) (fun n =>
      Rat.pow_nonneg (Rat.add_nonneg (by decide : (0:Rat) ≤ 1) Rat.natCast_nonneg))
  have he := mass_mul_right (Exponent.positiveLaw b.u b.depth) (fun _ => 1) 0
  simp only [Rat.mul_zero] at he; rw [he] at h
  have hp := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) h
  have hg := b.cap_bound
  unfold momentFactor; rw [Exponent.law_mean]; simp; grind only

/-- The suffix costs at most the cubic reserve times the entering divisor height cubed. -/
theorem reserve_bounds_scalar (K : Nat) (bs : List PrimeStage) (half : ∀ b ∈ bs, b.δ=1/2)
    (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) : scalarCost K bs ds ≤ (ds.length : Rat)^3*cubicReserve bs := by
  induction bs generalizing ds with
  | nil => simp [scalarCost,cubicReserve]
  | cons b bs ih =>
    let L := (ds.length : Rat)^3 * cubicReserve bs
    let μ := Exponent.positiveLaw b.u b.depth
    have hb := half_charge b (half b (by simp)) K ds hd
    have hhalf : ∀ c ∈ bs, c.δ = 1/2 := fun c h => half c (by simp [h])
    have he (v : Nat) : ((extend b.prime ds v).length : Rat)^3*cubicReserve bs = (1+(v : Rat))^3*L := by
      rw [length_extend,Rat.natCast_mul,Rat.natCast_add]; dsimp [L]; grind only
    have h := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (fun v => ih hhalf _ (positive_extend (by have := b.oneLt; omega : 0 < b.prime) hd v))
    simp only [he,mass_mul_right] at h
    have hh := Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos))
      b.cap_bound (ih hhalf ds hd) h
    simp only [scalarCost,cubicReserve,momentFactor,Exponent.law_mean,Bellman.kernel]
    unfold Bellman.kernel at hh; dsimp [L] at h hh; simp; grind only

/-- Starting after index `j`, each subsequent prime obeys R4's elementary lower bound. -/
def TailIndices (j : Nat) : List PrimeStage → Prop
  | [] => True
  | b::bs => 1001 ≤ b.prime ∧ 14*(j+1) < b.prime ∧ TailIndices (j+1) bs

private theorem stage_rates {j : Nat} {b : PrimeStage} (hp : 1001 ≤ b.prime) (hi : 14*(j+1) < b.prime) :
    140*((j : Rat)+1)*momentFactor b ≤ 140*((j : Rat)+1)+141 ∧
    140*((j : Rat)+1)^3*Tail.chargeScale*((32/27 : Rat)*(inverseGap b)^3) ≤ 139 := by
  let t := (b.prime : Rat)-1
  let v := inverseGap b
  let i := (j : Rat)+1
  have ht : 1000 ≤ t := by have H := Rat.natCast_le_natCast.mpr hp; dsimp [t]; grind
  have htv : t*v=1 := Rat.mul_inv_cancel _ (by grind)
  have hv : 0 ≤ v := Rat.le_of_lt (inverseGap_pos b)
  have h14 : 14*i ≤ t := by
    have H := Rat.natCast_le_natCast.mpr (show 14*(j+1)+1 ≤ b.prime from hi)
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at H
    dsimp [i,t]; grind
  have hc : Fibre.cap b.δ ≤ 2 := by
    have h := Fibre.cap_cancel b.delta_lt; have hδ := b.δHalf
    have H := Rat.mul_le_mul_of_nonneg_right hδ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)); grind only
  have H := Moment.large_prime_growth ht hv htv hc
  have H1 := Rat.mul_le_mul_of_nonneg_left (momentFactor_bound b) (show 0 ≤ 10*t by grind)
  have h0 : 0 ≤ i := by have := Rat.natCast_nonneg (a := j); dsimp [i]; grind
  constructor
  · change 140*i*(momentFactor b) ≤ 140*i+141
    by_cases h : 0 ≤ momentFactor b-1
    · have h2 := Rat.mul_le_mul_of_nonneg_right h14 h
      dsimp [v] at H; grind only
    · have h2 := Rat.mul_nonneg h0 (show 0 ≤ 1-momentFactor b by grind); grind only
  · have hA := Rat.mul_le_mul_of_nonneg_right h14 hv
    have hB := Rat.mul_nonneg (show 0 ≤ 14*i by grind) hv
    let z := 14*i*v
    have hl : 0 ≤ z := hB
    have hu : z ≤ 1 := by dsimp [z]; grind only
    have hge := Rat.pow_nonneg (n := 2) hl
    have hpoly := Rat.mul_nonneg (show 0 ≤ 1-z by grind) (show 0 ≤ 1+z+z^2 by grind)
    change 140*i^3*Tail.chargeScale*((32/27 : Rat)*v^3) ≤ 139
    dsimp [z] at hpoly; unfold Tail.chargeScale; grind only

/-- The finite rational form of the R4 infinite remainder, for every suffix length. -/
theorem reserve_bound {bs : List PrimeStage} {j : Nat} (hi : TailIndices j bs)
    {R M : Rat} (hR : 0 ≤ R) (hM : 0 ≤ M) (h : M ≤ R*(j : Rat)^2) :
    Tail.chargeScale*M*cubicReserve bs ≤ R := by
  induction bs generalizing j R M with
  | nil => simpa [cubicReserve] using hR
  | cons b bs ih =>
    obtain ⟨hg,hc⟩ := stage_rates hi.1 hi.2.1
    let N := M*momentFactor b
    let L := Tail.chargeScale*M*((32/27 : Rat)*(inverseGap b)^3)
    have hN : 0 ≤ N := Rat.mul_nonneg hM (factor_nonneg b)
    have h1 := Rat.mul_le_mul_of_nonneg_right hg hM
    have h2 := Rat.mul_le_mul_of_nonneg_right hc hM
    have hnew := Tail.reserve_step (j := (j : Rat)) (N := N) (L := L) Rat.natCast_nonneg hR h
      (by dsimp [N]; grind only) (by dsimp [L]; grind only)
    have hp : 0 < ((j : Rat)+1)^2 := Rat.pow_pos (by have := Rat.natCast_nonneg (a := j); grind)
    have hr : 0 ≤ R-L := by
      apply Rat.le_of_mul_le_mul_right (c := ((j : Rat)+1)^2) _ hp
      grind only
    have hh := ih hi.2.2 hr hN (by simpa using hnew)
    simp only [cubicReserve]; dsimp [N,L] at hh; grind only

end CoveringSystems.DivisorModel
