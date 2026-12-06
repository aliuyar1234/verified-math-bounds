import CoveringSystems.PrimeStep

namespace CoveringSystems

/-- Prime and padded exponent depth, with distortion parameter common to its fibres. -/
structure PrimeStage where
  prime : Nat
  oneLt : 1 < prime
  depth : Nat
  δ : Rat
  δNonneg : 0 ≤ δ
  δHalf : 2*δ ≤ 1

namespace PrimeStage

def u (b : PrimeStage) : Rat := (b.prime : Rat)⁻¹

theorem u_pos (b : PrimeStage) : 0 < b.u := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by have := b.oneLt; omega))

theorem delta_lt (b : PrimeStage) : b.δ < 1 := by have := b.δHalf; grind

theorem cap_bound (b : PrimeStage) : Fibre.cap b.δ*b.u ≤ 1 := by
  have h := Fibre.cap_cancel b.delta_lt
  have hp := b.δHalf
  have hcap := Rat.mul_le_mul_of_nonneg_right hp (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  have he : (b.prime : Rat)*b.u=1 := Rat.mul_inv_cancel _ (by simp; have := b.oneLt; omega)
  have hp2 := Rat.natCast_le_natCast.mpr b.oneLt
  have hmul := Rat.mul_le_mul_of_nonneg_right (show Fibre.cap b.δ ≤ (b.prime : Rat) by grind) (Rat.le_of_lt b.u_pos)
  grind only

theorem u_le_one (b : PrimeStage) : b.u ≤ 1 := by
  have h : (b.prime : Rat)*b.u=1 := Rat.mul_inv_cancel _ (by simp; have := b.oneLt; omega)
  have h1 := Rat.natCast_le_natCast.mpr (Nat.le_of_lt b.oneLt)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt b.u_pos)
  grind

/-- One index ends at its charged stage. Earlier indices specify the required exponents. -/
def Index : List PrimeStage → Type
  | [] => Empty
  | _::bs => Option (Nat × Index bs)

def potential : (bs : List PrimeStage) → (Index bs → Rat) → Rat
  | [], _ => 0
  | b::bs, x => Bellman.liftJoint b.δ b.u
      (fun z => potential bs (fun i => z (0,i)))
      (fun z => mass (Exponent.positiveLaw b.u b.depth) (fun v => potential bs (Columns.prefixSum z v))) x

theorem potential_dc (bs : List PrimeStage) : IncreasingDifferences (potential bs) := by
  induction bs with
  | nil => exact ⟨fun _ _ => Rat.le_refl, fun _ _ _ => Rat.le_refl⟩
  | cons b bs ih =>
    exact Columns.prime_step_dc b.δNonneg b.delta_lt (Rat.le_of_lt b.u_pos) b.cap_bound ih _
      (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one _) (Exponent.positiveLaw_total ..)

/-- Enlarging any set of admissible divisor columns can only increase the potential. -/
theorem pad {bs : List PrimeStage} {x y : Index bs → Rat} (hx : Nonneg x) (hxy : Below x y) :
    potential bs x ≤ potential bs y := (potential_dc bs).mono hx hxy

theorem potential_nonneg {bs : List PrimeStage} {x : Index bs → Rat} (hx : Nonneg x) : 0 ≤ potential bs x := by
  induction bs with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    let L := x none
    let z := fun i : Nat × Index bs => x (some i)
    have hz : Nonneg z := fun i => hx (.some i)
    have h0 := ih (x := fun i => z (0,i)) (fun i => hz (0,i))
    have hsum (n : Nat) : Nonneg (Columns.prefixSum z n) := by
      intro i
      have he : 0 ≤ Columns.extra z n i := by
        induction n with
        | zero => exact Rat.le_refl
        | succ k hk => exact Rat.add_nonneg hk (hz _)
      exact Rat.add_nonneg (hz _) he
    let μ := Exponent.positiveLaw b.u b.depth
    have H := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one b.depth)
      (f := fun _ => 0) (g := fun n => potential bs (Columns.prefixSum z n)) (fun n => ih (hsum n))
    have hzμ : mass μ (fun _ => 0) = 0 := by
      have h := mass_mul_right μ (fun _ => 1) 0
      simpa only [Rat.mul_zero] using h
    rw [show Exponent.positiveLaw b.u b.depth = μ from rfl, hzμ] at H
    have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := L) b.δNonneg b.delta_lt
    have ht := Rat.mul_nonneg (Rat.le_trans hl hm) (Rat.le_of_lt b.u_pos)
    have hle := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt b.u_pos)) b.cap_bound
    have hpos := Rat.mul_nonneg ht H
    have hneg := Rat.mul_nonneg (show 0 ≤ 1 - Fibre.goodDensity b.δ L*b.u by grind) h0
    have hcharge : 0 ≤ Fibre.charge b.δ L := by
      unfold Fibre.charge; split
      · exact Rat.le_refl
      · exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
    change 0 ≤ Bellman.joint b.δ L b.u _ _
    unfold Bellman.joint Bellman.kernel; grind

end PrimeStage
end CoveringSystems
