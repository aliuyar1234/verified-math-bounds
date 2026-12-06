import CoveringSystems.ProfileCost
import CoveringSystems.FirstMoment
import CoveringSystems.EarlyBound

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- Conditional cost for retained positive exponents, with a linear upper bound after the last row. -/
def geometricRow (u gap : Rat) (row : Nat → Rat) (slope : Rat) (i : Nat) : Nat → Rat
  | 0 => slope*((i : Rat)+2+gap)
  | k+1 => (1-u)*row (i+1)+u*geometricRow u gap row slope (i+1) k

/-- Only the first k positive exponents are individually priced. The bound is uniform
in all larger depths of the prime coordinate. -/
theorem geometricRow_bound (b : PrimeStage) (f row : Nat → Rat) {slope : Rat} (hs : 0 ≤ slope)
    (linear : ∀ v, f v ≤ slope*((v : Rat)+1)) (i k n : Nat) (hn : k ≤ n)
    (points : ∀ v, i < v → v ≤ i+k → f v ≤ row v) :
    mass (Exponent.positiveLaw b.u n) (fun v => f (i+v)) ≤
      geometricRow b.u (inverseGap b) row slope i k := by
  induction k generalizing n i with
  | zero =>
    have hm := mass_mono (Exponent.positiveLaw_positive (Rat.le_of_lt b.u_pos) b.u_le_one n)
      (f := fun v => f (i+v)) (g := fun v : Nat => ((i : Rat)+1+(v : Rat))*slope) (fun v => by
        have h := linear (i+v); rw [Rat.natCast_add] at h; grind only)
    rw [mass_mul_right] at hm
    have hh := Rat.mul_le_mul_of_nonneg_right (positive_mean b n ((i : Rat)+1)) hs
    simp only [geometricRow]; grind only
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Exponent.positiveLaw,mass,Exponent.mass_map_scale _ (·+1) _ b.u,geometricRow]
      have h := ih (i+1) n (by omega) (fun v h1 h2 => points v (by omega) (by omega))
      have ht := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt b.u_pos)
      have hh := Rat.mul_le_mul_of_nonneg_left (points (i+1) (by omega) (by omega))
        (show 0 ≤ 1-b.u by have := b.u_le_one; grind only)
      simp only [Nat.add_assoc,Nat.add_comm 1] at ht ⊢
      grind only

theorem joint_linear (K : Nat) (bs : List PrimeStage) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    jointCost K bs ds ≤ (ds.length : Rat)*((bs.map firstFactor).prod-1) := by
  have h := saving_nonneg K bs ds
  unfold saving at h
  exact Rat.le_trans (by grind only) (unrestricted_reference K bs ds hd)

/-- Soundness of an upper certificate at one node. The zero row, retained positive rows,
and linear slope can all be certified independently. -/
theorem joint_row_upper (K : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat)
    (row : Nat → Rat) {X A slope : Rat} (k : Nat) (hk : k ≤ b.depth)
    (zero : jointCost K bs ds ≤ X) (load : (ds.map (fun d => localLoad K d b)).sum ≤ A)
    (hs : 0 ≤ slope) (linear : ∀ v, jointCost K bs (extend b.prime ds v) ≤ slope*((v : Rat)+1))
    (points : ∀ v, 0 < v → v ≤ k → jointCost K bs (extend b.prime ds v) ≤ row v) :
    jointCost K (b::bs) ds ≤ Bellman.joint b.δ A b.u X
      (max X (geometricRow b.u (inverseGap b) row slope 0 k)) := by
  let L := (ds.map (fun d => localLoad K d b)).sum
  let Y := max X (geometricRow b.u (inverseGap b) row slope 0 k)
  have hy : mass (Exponent.positiveLaw b.u b.depth) (fun v => jointCost K bs (extend b.prime ds v)) ≤ Y := by
    refine Rat.le_trans ?_ (show geometricRow b.u (inverseGap b) row slope 0 k ≤ Y by dsimp [Y]; grind)
    simpa using geometricRow_bound b _ row hs linear 0 k b.depth hk (by simpa using points)
  have ⟨hl, hm, hc⟩ := Fibre.density_bounds (α := L) b.δNonneg b.delta_lt
  have hu := Rat.le_of_lt b.u_pos
  have hj : jointCost K (b::bs) ds ≤ Bellman.joint b.δ L b.u X Y := by
    have h1 := Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_trans hl hm) hu)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc hu) b.cap_bound) zero hy
    have h2 := Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) hu) b.cap_bound zero hy
    change max _ _ ≤ max _ _
    dsimp [L,Y] at h1 h2 ⊢; grind
  have hxy : X ≤ Y := by dsimp [Y]; grind
  have h := Bellman.scalar_mono b.delta_lt (Rat.mul_nonneg hu (show 0 ≤ Y-X by grind only)) load
  apply Rat.le_trans hj
  rw [Bellman.joint_scalar,Bellman.joint_scalar]; dsimp [L,Y] at *; grind only

end CoveringSystems.DivisorModel
