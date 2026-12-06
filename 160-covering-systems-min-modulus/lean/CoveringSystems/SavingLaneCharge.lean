import CoveringSystems.SavingLaneArithmetic

namespace CoveringSystems.SavingLedger.PackedLanes.Charge
open Arithmetic

private theorem pack_sub {n f g} (le : ∀ i, i<n → g i≤f i) :
    pack 256 n f-pack 256 n g=pack 256 n (fun i => f i-g i) := by
  have d : pack 256 n (fun i => f i-g i)+pack 256 n g = pack 256 n f := by
    rw [←encode_add]; exact encode_eq _ _ (fun i hi => Nat.sub_add_cancel (le i hi))
  omega

def lower (n x y : Nat) := x-sub 255 n x y

theorem lower_eq {n f g} (lf : ∀ i, i<n → f i<2^255) (rg : ∀ i, i<n → g i<2^255) :
    lower n (pack 256 n f) (pack 256 n g)=pack 256 n (fun i => min (f i) (g i)) := by
  unfold lower; rw [sub_pack lf rg,pack_sub (fun i _ => Nat.sub_le (f i) (g i))]
  exact encode_eq _ _ (fun i _ => by omega)

def upper (n x y : Nat) := y+sub 255 n x y

theorem upper_eq {n f g} (lf : ∀ i, i<n → f i<2^255) (rg : ∀ i, i<n → g i<2^255) :
    upper n (pack 256 n f) (pack 256 n g)=pack 256 n (fun i => max (f i) (g i)) := by
  unfold upper; rw [sub_pack lf rg,←encode_add]; exact encode_eq _ _ (fun i _ => by omega)

private theorem prod_lt {x y a b : Nat} (l : x<2^a) (r : y<2^b) : x*y<2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt r)) (Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _))

private theorem small_prod {x y : Nat} (l : x≤2^64) (r : y<2^80) : x*y<2^145 := by
  have l' : x<2^65 := by omega
  exact prod_lt l' r

private theorem scaledWord {n : Nat} (f : Nat → Nat) (size : ∀ i, i<n → f i<2^146) :
    slice 256 n 64 96 (pack 256 n f) = pack 256 n (fun i => f i/2^64) := by
  rw [slice_pack (by decide) (by decide) (fun i hi => Nat.lt_trans (size i hi) (by decide : 2^146<2^256))]
  apply encode_eq; intro i hi
  rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_trans (size i hi) (by decide))

def variableMix (n w x y : Nat) :=
  slice 256 n 64 96 (2^64*x-multiply 256 n w x 65+multiply 256 n w y 65)

private theorem multiply_weight {n w f} (weight : ∀ i, i<n → w i≤2^64) (small : ∀ i, i<n → f i<2^80) :
    multiply 256 n (pack 256 n w) (pack 256 n f) 65=pack 256 n (fun i => w i*f i) := by
  have wb (i : Nat) (hi : i<n) : w i<2^65 := by have := weight i hi; omega
  rw [multiply_pack (by decide) (fun i hi => Nat.lt_trans (wb i hi) (by decide)) (fun i hi => Nat.lt_trans (small i hi) (by decide)) _ (by decide)]
  exact encode_eq _ _ (fun i hi => by rw [Nat.mod_eq_of_lt (wb i hi)])

theorem variableMix_eq {n w f g} (weight : ∀ i, i<n → w i≤2^64) (lf : ∀ i, i<n → f i<2^80) (rg : ∀ i, i<n → g i<2^80) :
    variableMix n (pack 256 n w) (pack 256 n f) (pack 256 n g) = pack 256 n (fun i => mix (2^64) (w i) (f i) (g i)) := by
  unfold variableMix
  rw [multiply_weight weight lf,multiply_weight weight rg,←encode_mul,
    pack_sub (fun i hi => Nat.mul_le_mul_right (f i) (weight i hi)),←encode_add]
  have exactNum (i : Nat) : 2^64*f i-w i*f i+w i*g i = (2^64-w i)*f i+w i*g i := by rw [Nat.sub_mul]
  rw [scaledWord]
  · apply encode_eq; intro i hi; unfold mix; rw [exactNum]
  · intro i hi; rw [exactNum]; have := small_prod (Nat.sub_le (2^64) (w i)) (lf i hi); have := small_prod (weight i hi) (rg i hi); omega

def constantMix (n w x y : Nat) := slice 256 n 64 96 ((2^64-w)*x+w*y)

theorem constantMix_eq {n w f g} (weight : w≤2^64) (lf : ∀ i, i<n → f i<2^80) (rg : ∀ i, i<n → g i<2^80) :
    constantMix n w (pack 256 n f) (pack 256 n g) = pack 256 n (fun i => mix (2^64) w (f i) (g i)) := by
  unfold constantMix
  rw [←encode_mul,←encode_mul,←encode_add]; apply scaledWord
  intro i hi; have := small_prod (Nat.sub_le (2^64) w) (lf i hi); have := small_prod weight (rg i hi); omega

theorem mix_small {w f g : Nat} (weight : w≤2^64) (lf : f<2^80) (rg : g<2^80) :
    mix (2^64) w f g<2^82 := by
  unfold mix
  apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
  have := small_prod (Nat.sub_le (2^64) w) lf; have := small_prod weight rg; omega

def bonus (n w x : Nat) := slice 256 n 64 96 (multiply 256 n w x 65)

theorem bonus_eq {n w f} (weight : ∀ i, i<n → w i≤2^64) (lf : ∀ i, i<n → f i<2^80) :
    bonus n (pack 256 n w) (pack 256 n f)=pack 256 n (fun i => w i*f i/2^64) := by
  unfold bonus; rw [multiply_weight weight lf]; apply scaledWord
  intro i hi; exact Nat.lt_trans (small_prod (weight i hi) (lf i hi)) (by decide)

/-- The good branch and the full-cap branch share their price inputs. Each
prime supplies two constant full-cap weights for all rows in the block. -/
def payment (n fl fh gl gh disc penalty x y reply : Nat) :=
  let good := lower n (variableMix n gl x y) (variableMix n gh x y) + bonus n disc reply
  let full := lower n (constantMix n fl x y) (constantMix n fh x y) + penalty
  lower n good full

theorem payment_eq {n fl fh : Nat} {gl gh disc fee f g resp : Nat → Nat}
    (flb : fl≤2^64) (fhb : fh≤2^64) (glb : ∀ i, i<n → gl i≤2^64) (ghb : ∀ i, i<n → gh i≤2^64)
    (db : ∀ i, i<n → disc i≤2^64) (pb : ∀ i, i<n → fee i<2^80)
    (lf : ∀ i, i<n → f i<2^80) (rg : ∀ i, i<n → g i<2^80) (rb : ∀ i, i<n → resp i<2^80) :
    payment n fl fh (pack 256 n gl) (pack 256 n gh) (pack 256 n disc) (pack 256 n fee)
      (pack 256 n f) (pack 256 n g) (pack 256 n resp) =
      pack 256 n (fun i => step (2^64) ⟨gl i,gh i,fl,fh,disc i,fee i⟩ (f i) (g i) (resp i)) := by
  have bound (w : Nat → Nat) (cap : ∀ i, i<n → w i≤2^64) (i : Nat) (hi : i<n) :
      mix (2^64) (w i) (f i) (g i)<2^255 := Nat.lt_trans (mix_small (cap i hi) (lf i hi) (rg i hi)) (by decide)
  unfold payment
  rw [variableMix_eq glb lf rg, variableMix_eq ghb lf rg, constantMix_eq flb lf rg, constantMix_eq fhb lf rg,
    bonus_eq db rb,lower_eq (bound _ glb) (bound _ ghb),lower_eq (bound _ (fun _ _=>flb)) (bound _ (fun _ _=>fhb)),←encode_add,←encode_add]
  apply lower_eq
  · intro i hi; have := mix_small (glb i hi) (lf i hi) (rg i hi); have := small_prod (db i hi) (rb i hi)
    have := Nat.div_le_self (disc i*resp i) (2^64); omega
  · intro i hi; have := mix_small flb (lf i hi) (rg i hi); have := pb i hi; omega

end CoveringSystems.SavingLedger.PackedLanes.Charge
