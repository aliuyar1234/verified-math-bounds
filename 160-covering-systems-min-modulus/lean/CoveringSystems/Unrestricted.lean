import CoveringSystems.Horizon
import CoveringSystems.Moment

namespace CoveringSystems.DivisorModel
open PrimeStage

def inverseGap (b : PrimeStage) : Rat := ((b.prime : Rat)-1)⁻¹

theorem inverseGap_pos (b : PrimeStage) : 0 < inverseGap b := by
  have h := Rat.natCast_lt_natCast.mpr b.oneLt
  exact Rat.inv_pos.mpr (by simp at h; grind)

theorem inverseGap_identity (b : PrimeStage) : (1-b.u)*inverseGap b = b.u := by
  have hP : (b.prime : Rat)*b.u=1 := Rat.mul_inv_cancel _ (by have := b.oneLt; simp; omega)
  have h1 := Rat.natCast_lt_natCast.mpr b.oneLt
  have he : ((b.prime : Rat)-1)*inverseGap b=1 := Rat.mul_inv_cancel _ (by simp at h1; grind)
  grind only

theorem localLoad_unrestricted (K d : Nat) (b : PrimeStage) (hd : 0 < d) :
    localLoad K d b ≤ inverseGap b := by
  apply Geometric.finite_le (p := b.prime) (Rat.le_of_lt b.u_pos) (by have := b.oneLt; omega)
    (fun _ => inverseGap b) (fun _ _ => Rat.le_of_lt (inverseGap_pos b)) _ hd (b.depth+1)
  intro x _; have := inverseGap_identity b; have := b.u_pos; split <;> grind only

theorem load_unrestricted (K : Nat) (ds : List Nat) (b : PrimeStage) (hd : ∀ d ∈ ds, 0 < d) :
    (ds.map (fun d => localLoad K d b)).sum ≤ (ds.length : Rat)*inverseGap b := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := ih (fun q hq => hd q (by simp [hq]))
    have h2 := localLoad_unrestricted K d b (hd d (by simp))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind only

theorem length_extend (p : Nat) (ds : List Nat) (e : Nat) : (extend p ds e).length = ds.length*(e+1) := by
  induction e with
  | zero => simp [extend]
  | succ e ih => simp only [extend,List.length_append,List.length_map,ih]; grind only

theorem positive_extend {p : Nat} (hp : 0 < p) {ds : List Nat} (hd : ∀ d ∈ ds, 0 < d) (v : Nat) :
    ∀ x ∈ extend p ds v, 0 < x := by
  induction v with
  | zero => exact hd
  | succ v ih =>
    intro x h
    rcases List.mem_append.mp h with h | h
    · exact ih x h
    · obtain ⟨d,h0,rfl⟩ := List.mem_map.mp h; exact Nat.mul_pos (hd _ h0) (Nat.pow_pos hp)

def momentFactor (b : PrimeStage) := mass (Exponent.law b.u (Fibre.cap b.δ) b.depth)
  (fun t => (1+(t : Rat))^3)

theorem momentFactor_bound (b : PrimeStage) : momentFactor b ≤
    1+Fibre.cap b.δ*(7*inverseGap b+12*(inverseGap b)^2+6*(inverseGap b)^3) :=
  Moment.exponent_third_moment (Rat.le_of_lt b.u_pos) (Rat.le_of_lt (inverseGap_pos b))
    (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (inverseGap_identity b) b.depth

private theorem expect_congr (bs : List PrimeStage) {f g : List Nat → Rat} (h : ∀ ds, f ds=g ds) (ds : List Nat) :
    expectation bs f ds = expectation bs g ds := by
  induction bs generalizing ds with
  | nil => exact h ds
  | cons b bs ih => simp only [expectation, ih]

theorem moment_product (bs : List PrimeStage) (ds : List Nat) :
    expectation bs (fun xs => (xs.length : Rat)^3) ds = (ds.length : Rat)^3 * (bs.map momentFactor).prod := by
  induction bs generalizing ds with
  | nil => simp [expectation]
  | cons b bs ih =>
    let μ := Exponent.positiveLaw b.u b.depth
    let k := (ds.length : Rat)^3*(bs.map momentFactor).prod
    have he (v : Nat) : ((extend b.prime ds v).length : Rat)^3*(bs.map momentFactor).prod = (1+(v : Rat))^3*k := by
      rw [length_extend,Rat.natCast_mul,Rat.natCast_add]; dsimp [k]; grind only
    simp only [expectation,ih,he,mass_mul_right,List.map_cons,List.prod_cons,momentFactor,Exponent.law_mean,Bellman.kernel]
    dsimp [k]; grind only

theorem half_charge (b : PrimeStage) (hδ : b.δ=1/2) (K : Nat) (ds : List Nat) (hd : ∀ d ∈ ds, 0 < d) :
    Fibre.charge b.δ ((ds.map (fun d => localLoad K d b)).sum) ≤
      (32/27 : Rat) * (ds.length : Rat)^3 * (inverseGap b)^3 := by
  let x := (ds.length : Rat)*inverseGap b
  have h := hinge_mono b.delta_lt (load_unrestricted K ds b hd)
  have hnon := Rat.mul_nonneg (Rat.natCast_nonneg (a := ds.length)) (Rat.le_of_lt (inverseGap_pos b))
  have hn := Tail.cubic_hinge (x := 1/2) (by grind) hnon
  have hs : Fibre.cap b.δ=2 := by rw [hδ]; decide +kernel
  apply Rat.le_trans h
  rw [Fibre.charge,hs,hδ]
  split <;> grind

end CoveringSystems.DivisorModel
