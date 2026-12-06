import CoveringSystems.AtomLaw
import CoveringSystems.TwoPrimes

namespace CoveringSystems.DivisorModel
open PrimeStage

theorem expectation_constant (bs : List PrimeStage) (k : Rat) (ds : List Nat) :
    expectation bs (fun _ => k) ds = k := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih =>
    rw [expectation_step,mass_congr _ (fun v => ih (extend b.prime ds v))]
    have h := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) k
    simpa only [Rat.one_mul,Exponent.law_total] using h

theorem expectation_add (bs : List PrimeStage) (f g : List Nat → Rat) (ds : List Nat) :
    expectation bs (fun xs => f xs+g xs) ds = expectation bs f ds+expectation bs g ds := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [expectation_step,ih,mass_add]

theorem expectation_sub (bs : List PrimeStage) (f g : List Nat → Rat) (ds : List Nat) :
    expectation bs (fun xs => f xs-g xs) ds = expectation bs f ds-expectation bs g ds := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [expectation_step,ih,Fibre.mass_sub]

theorem expectation_scale (bs : List PrimeStage) (f : List Nat → Rat) (k : Rat) (ds : List Nat) :
    expectation bs (fun xs => f xs*k) ds = expectation bs f ds*k := by
  induction bs generalizing ds with
  | nil => rfl
  | cons b bs ih => simp only [expectation_step,ih,mass_mul_right]

theorem expectation_ordered (bs : List PrimeStage) {ds : List Nat} (hd : ∀ d ∈ ds, 0 < d)
    {f g : List Nat → Rat} (h : ∀ xs, (∀ x ∈ xs, 0 < x) → f xs ≤ g xs) :
    expectation bs f ds ≤ expectation bs g ds := by
  induction bs generalizing ds with
  | nil => exact h ds hd
  | cons b bs ih =>
    simp only [expectation_step]
    apply mass_mono (law_positive b)
    exact fun e => ih (positive_extend (by have := b.oneLt; omega : 0 < b.prime) hd e)

def idealColumn (b : PrimeStage) (d : Nat) : Rat :=
  (Early.column b.prime d : Rat)*b.u^14*inverseGap b

def deficit (b : PrimeStage) (d : Nat) := inverseGap b - idealColumn b d

def shortfall (b : PrimeStage) (ds : List Nat) := max 0 (b.δ-linearValue (idealColumn b) ds)

def smallLimit (b : PrimeStage) := 13224 / b.prime + 1

theorem ideal_nonneg (b : PrimeStage) (d : Nat) : 0 ≤ idealColumn b d :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg (Rat.le_of_lt b.u_pos))) (Rat.le_of_lt (inverseGap_pos b))

theorem ideal_full (b : PrimeStage) {d : Nat} (h : smallLimit b ≤ d) :
    idealColumn b d = inverseGap b := by
  have hp : 0 < b.prime := by have := b.oneLt; omega
  have hdiv : 13224 / b.prime < d := h
  have hk : 13225 ≤ d*b.prime := (Nat.div_lt_iff_lt_mul hp).mp hdiv
  have hc : Early.column b.prime d = b.prime^14 := by
    change (if 13225 ≤ d*b.prime then _ else _) = _; rw [ite_eq_left hk]
  unfold idealColumn PrimeStage.u; rw [hc,PrimeStep.power_inv_cancel hp, Rat.one_mul]

private theorem shortfall_zero (b : PrimeStage) (smallCap : b.δ ≤ inverseGap b) (xs : List Nat) (n : Nat)
    (hn : n ∈ xs) (hl : smallLimit b ≤ n) : shortfall b xs=0 := by
  have he := ideal_full b hl
  have hle : idealColumn b n ≤ linearValue (idealColumn b) xs := by
    induction xs with
    | nil => simp at hn
    | cons x xs ih =>
      have h := ideal_nonneg b x
      have hh := weight_nonneg xs _ (ideal_nonneg b)
      unfold linearValue at *; simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hn with hx | hx
      · subst x; grind only
      · have := ih hx; grind only
  unfold shortfall; grind

private theorem linear_deficit (b : PrimeStage) (xs : List Nat) :
    linearValue (idealColumn b) xs = (xs.length : Rat)*inverseGap b - linearValue (deficit b) xs := by
  induction xs with
  | nil => simp [linearValue,Rat.zero_mul]; grind only
  | cons d xs ih =>
    simp only [linearValue,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,deficit] at ih ⊢
    grind only

def priced (b : PrimeStage) (xs : List Nat) := Fibre.charge b.δ (linearValue (fun d => localLoad 13225 d b) xs)

private theorem local_upper (b : PrimeStage) (xs : List Nat) (pos : ∀ d ∈ xs, 0 < d) :
    priced b xs ≤ (((xs.length : Rat)*inverseGap b-linearValue (deficit b) xs)-b.δ+shortfall b xs)*Fibre.cap b.δ := by
  have h : linearValue (fun d => localLoad 13225 d b) xs ≤ linearValue (idealColumn b) xs := by
    induction xs with
    | nil => exact Rat.le_refl
    | cons x xs ih =>
      have hs := ih (fun d h => pos d (by simp [h]))
      have hyp := Early.columnAt_bound b (pos x (by simp)) 14 (b.depth+1)
      change localLoad 13225 x b ≤ idealColumn b x at hyp
      simp only [linearValue,List.map_cons,List.sum_cons] at hs ⊢; grind only
  have hc := hinge_mono b.delta_lt h
  rw [← linear_deficit]
  unfold priced; apply Rat.le_trans hc
  unfold shortfall Fibre.charge; rw [Rat.max_def]; split <;> split <;> grind only

/-- Finite price for a scheduled early prime, using the product upper mean and exact
values for the divisor deduction and the small-atom shortfall. -/
def earlyPrice (pre : List PrimeStage) (b : PrimeStage) : Rat :=
  (((pre.map firstFactor).prod*inverseGap b - divisorFold (smallLimit b) (deficit b) pre 1)
    - b.δ + atomFold (smallLimit b) (shortfall b) pre 1 [1])*Fibre.cap b.δ

theorem price_with_shortfall (pre : List PrimeStage) (b : PrimeStage) {U : Rat}
    (hu : expectation pre (shortfall b) [1] ≤ U)
    (depth : ∀ r ∈ pre, 14 ≤ r.depth) :
    expectation pre (priced b) [1] ≤ (((pre.map firstFactor).prod*inverseGap b -
      divisorFold (smallLimit b) (deficit b) pre 1)-b.δ+U)*Fibre.cap b.δ := by
  have hs : smallLimit b ≤ 13225 := by unfold smallLimit; have := Nat.div_le_self 13224 b.prime; omega
  have hd := divisorFold_exact pre (deficit b) hs (fun d h => by unfold deficit; rw [ideal_full b h]; grind only)
    (fun r hr => by have := depth r hr; omega) [1] (by simp)
  have hm := mean_height pre [1]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_ofNat,Rat.one_mul] at hm
  have h := expectation_ordered pre (ds := [1]) (by simp) (local_upper b)
  rw [expectation_scale,expectation_add,expectation_sub,expectation_constant,expectation_sub,expectation_scale,hd] at h
  simp only [linearValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at h
  have hx := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (inverseGap_pos b))
  apply Rat.le_trans h
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Fibre.cap_pos b.delta_lt))
  grind only

theorem expected_early_price (pre : List PrimeStage) (b : PrimeStage) (smallCap : b.δ ≤ inverseGap b)
    (depth : ∀ r ∈ pre, 14 ≤ r.depth) :
    expectation pre (priced b) [1] ≤ earlyPrice pre b := by
  have hs : smallLimit b ≤ 13225 := by unfold smallLimit; have := Nat.div_le_self 13224 b.prime; omega
  have ha := atomFold_exact pre (shortfall b) hs (shortfall_zero b smallCap) depth [1] 1 (by decide) (by simp)
  exact price_with_shortfall pre b (by rw [ha]; exact Rat.le_refl) depth

end CoveringSystems.DivisorModel
