import CoveringSystems.ProfileRow
import CoveringSystems.ScalarDebit

namespace CoveringSystems.DivisorModel
open PrimeStage

/-- Expected excess of a multiple of the divisor count over a threshold. -/
def heightHinge (pre : List PrimeStage) (d t : Rat) : Rat :=
  expectation pre (fun ds => max 0 (d*(ds.length : Rat)-t)) [1]

private theorem expectation_mass (pre : List PrimeStage) (law : List (α × Rat))
    (f : α → List Nat → Rat) (ds : List Nat) :
    expectation pre (fun xs => mass law (fun v => f v xs)) ds =
      mass law (fun v => expectation pre (f v) ds) := by
  induction law with
  | nil => exact expectation_constant .. 
  | cons z zs ih =>
    simp only [mass]
    rw [expectation_add,← ih]
    suffices h : expectation pre (fun xs => z.2*f z.1 xs) ds=z.2*expectation pre (f z.1) ds by rw [h]
    simp only [Rat.mul_comm z.2,expectation_scale]

theorem expectation_concat (pre bs : List PrimeStage) (f : List Nat → Rat) (ds : List Nat) :
    expectation (pre++bs) f ds = expectation pre (expectation bs f) ds := by
  induction pre generalizing ds with
  | nil => rfl
  | cons b pre ih => simp only [List.cons_append,expectation_step,ih]

theorem heightHinge_step (pre : List PrimeStage) (b : PrimeStage) (d t : Rat) :
    heightHinge (pre++[b]) d t = mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
      (fun e => heightHinge pre (d*((e : Rat)+1)) t) := by
  unfold heightHinge
  rw [expectation_concat]
  let law := Exponent.law b.u (Fibre.cap b.δ) b.depth
  let f (e : Nat) (xs : List Nat) := max 0 (d*((e : Rat)+1)*(xs.length : Rat)-t)
  have he (xs : List Nat) :
      expectation [b] (fun ds => max 0 (d*(ds.length : Rat)-t)) xs = mass law (fun v => f v xs) := by
    rw [expectation_step]
    apply mass_congr
    intro e
    change max 0 (d*((extend b.prime xs e).length : Rat)-t) = _
    rw [length_extend,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    unfold f; congr 2; grind only
  rw [funext he]
  exact expectation_mass pre law f [1]

theorem heightHinge_linear (pre : List PrimeStage) {d t : Rat} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    heightHinge pre d t ≤ d*(pre.map firstFactor).prod := by
  have h := expectation_ordered pre (ds := [1]) (by simp)
    (f := fun ds => max 0 (d*(ds.length : Rat)-t))
    (g := fun ds => (ds.length : Rat)*d)
    (fun ds _ => by have := Rat.mul_nonneg hd (Rat.natCast_nonneg (a := ds.length)); grind)
  rw [expectation_scale] at h
  have hmean := mean_height pre [1]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul] at hmean
  have hh := Rat.mul_le_mul_of_nonneg_right hmean hd
  unfold heightHinge; grind only

/-- Convex interpolation on the threshold grid. The two coefficients include
the multiplier d, so no division of the strike is needed. -/
theorem heightHinge_chord (pre : List PrimeStage) {l r d t x y : Rat}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hd : l+r=d) (ht : l*x+r*y=t) :
    heightHinge pre d t ≤ heightHinge pre 1 x*l+heightHinge pre 1 y*r := by
  unfold heightHinge
  rw [← expectation_scale,← expectation_scale,← expectation_add]
  apply expectation_ordered pre (by simp)
  intro ds _
  let a := (ds.length : Rat)
  have hc (z : Rat) : 0 ≤ max 0 (a-z) ∧ a-z ≤ max 0 (a-z) := by grind
  have h1 := Rat.mul_nonneg (hc x).1 hl
  have h2 := Rat.mul_nonneg (hc y).1 hr
  have h3 := Rat.mul_le_mul_of_nonneg_right (hc x).2 hl
  have h4 := Rat.mul_le_mul_of_nonneg_right (hc y).2 hr
  change max 0 (d*a-t) ≤ max 0 (1*a-x)*l+max 0 (1*a-y)*r
  rw [← hd,← ht]
  grind

/-- One complete prime step for a row of upper bounds. The row at indices
1 through k covers positive exponents and the terminal mean covers the tail. -/
theorem heightHinge_row (pre : List PrimeStage) (b : PrimeStage) {t X M : Rat}
    (ht : 0 ≤ t) (hM : (pre.map firstFactor).prod ≤ M)
    (zero : heightHinge pre 1 t ≤ X) (row : Nat → Rat) (k : Nat) (hk : k ≤ b.depth)
    (points : ∀ e, 0 < e → e ≤ k → heightHinge pre ((e : Rat)+1) t ≤ row e) :
    heightHinge (pre++[b]) 1 t ≤ Bellman.kernel (Fibre.cap b.δ) b.u X
      (geometricRow b.u (inverseGap b) row M 0 k) := by
  have linear (v : Nat) : heightHinge pre ((v : Rat)+1) t ≤ M*((v : Rat)+1) := by
    have hv : 0 ≤ (v : Rat)+1 := by have := Rat.natCast_nonneg (a := v); grind only
    have H := Rat.mul_le_mul_of_nonneg_left hM hv
    have L := heightHinge_linear pre hv ht
    grind only
  have bound := geometricRow_bound b (fun v : Nat => heightHinge pre ((v : Rat)+1) t) row
    (Rat.le_trans (first_prod_nonneg pre) hM) linear 0 k b.depth hk (by simpa using points)
  rw [heightHinge_step,Exponent.law_mean]
  simp only [Rat.one_mul,Nat.zero_add] at bound ⊢
  apply Bellman.kernel_mono (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (Rat.le_of_lt b.u_pos)) b.cap_bound _ bound
  simpa only [Rat.natCast_ofNat,Rat.zero_add] using zero

end CoveringSystems.DivisorModel
