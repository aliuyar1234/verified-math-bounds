import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Dobrowolski.Auxiliary

open Real Finset

set_option exponentiation.threshold 16384

abbrev Terms := List (ℕ × List ℤ)

def terms : Terms := [
  (678,[0,1]), (600,[-1,1]), (115,[-2,1]), (214,[1,-3,1]),
  (24,[2,-4,1]), (69,[-1,6,-5,1]), (8,[-1,8,-6,1]),
  (5,[-2,9,-6,1]), (23,[1,-7,13,-7,1])]

def absoluteTerms : Terms := terms.map (fun (n,p) => (n,p.map abs))

noncomputable def poly (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun a z => (a : ℝ) + x*z) 0

noncomputable def product (t : Terms) (x : ℝ) : ℝ :=
  (t.map fun (w,p) => |poly p x| ^ w).prod

private def interval (l u : ℚ) (p : List ℤ) : ℚ × ℚ :=
  p.foldr (fun a ⟨lo,hi⟩ =>
    ((a:ℚ) + min (l*lo) (u*lo), (a:ℚ) + max (l*hi) (u*hi))) (0,0)

private def upper (l u : ℚ) (p : List ℤ) : ℚ :=
  let v := interval l u p
  max |v.1| |v.2|

private theorem encloses {l u : ℚ} {x : ℝ} (hl : 0 ≤ l) (hx : (l:ℝ) ≤ x) (hu : x ≤ u)
    (p : List ℤ) : ((interval l u p).1 : ℝ) ≤ poly p x ∧ poly p x ≤ (interval l u p).2 := by
  induction p with
  | nil => simp [poly, interval]
  | cons a p ih =>
    let lo : ℝ := ((interval l u p).1 : ℝ)
    let hi : ℝ := ((interval l u p).2 : ℝ)
    have hx0 : 0 ≤ x := (show 0 ≤ (l:ℝ) by exact_mod_cast hl).trans hx
    have low : min ((l:ℝ)*lo) ((u:ℝ)*lo) ≤ x*lo := by
      by_cases h : 0 ≤ lo
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx h)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge h))
    have high : x*hi ≤ max ((l:ℝ)*hi) ((u:ℝ)*hi) := by
      by_cases h : 0 ≤ hi
      · exact (mul_le_mul_of_nonneg_right hu h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx (le_of_not_ge h)).trans (le_max_left _ _)
    change (↑((a:ℚ) + min (l*(interval l u p).1) (u*(interval l u p).1)) : ℝ) ≤
      (a:ℝ)+x*poly p x ∧ (a:ℝ)+x*poly p x ≤
        (↑((a:ℚ)+max (l*(interval l u p).2) (u*(interval l u p).2)) : ℝ)
    push_cast
    exact ⟨add_le_add_right (low.trans (mul_le_mul_of_nonneg_left ih.1 hx0)) _,
      add_le_add_right ((mul_le_mul_of_nonneg_left ih.2 hx0).trans high) _⟩

private theorem abs_le_upper {l u : ℚ} {x : ℝ} (hl : 0 ≤ l) (hx : (l:ℝ) ≤ x) (hu : x ≤ u)
    (p : List ℤ) : |poly p x| ≤ (upper l u p : ℝ) := by
  obtain ⟨h₁,h₂⟩ := encloses hl hx hu p
  simp only [upper, Rat.cast_max, Rat.cast_abs]
  have hm := le_max_left (abs ((interval l u p).1 : ℝ)) (abs ((interval l u p).2 : ℝ))
  exact abs_le.mpr ⟨(neg_le_neg hm).trans ((neg_abs_le _).trans h₁),
    h₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private def upperProduct (t : Terms) (l u : ℚ) : ℚ :=
  (t.map fun (w,p) => (upper l u p)^w).prod

private theorem product_nonneg (t : Terms) (x : ℝ) : 0 ≤ product t x := by
  apply List.prod_nonneg
  simp only [List.mem_map, Prod.exists, forall_exists_index, and_imp]
  rintro _ a b _ rfl
  positivity

private theorem encloses_product {l u : ℚ} {x : ℝ} (hl : 0 ≤ l) (hx : (l:ℝ) ≤ x) (hu : x ≤ u)
    (t : Terms) : product t x ≤ (upperProduct t l u : ℝ) := by
  induction t with
  | nil => simp [product, upperProduct]
  | cons head ts ih =>
    rcases head with ⟨w,p⟩
    change |poly p x|^w * product ts x ≤ (↑((upper l u p)^w * upperProduct ts l u) : ℝ)
    push_cast
    have hprod := product_nonneg ts x
    have hab := abs_le_upper hl hx hu p
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hab w) ih hprod
      (pow_nonneg ((abs_nonneg _).trans hab) w)

private def expPoly (x : ℚ) : ℚ := ∑ k ∈ range 17, x^k / k.factorial

private theorem expPoly_le {l : ℚ} (hl : 0 ≤ l) :
    (expPoly l : ℝ) ≤ exp (l:ℝ) := by
  simpa [expPoly] using sum_le_exp_of_nonneg (show 0 ≤ (l:ℝ) by exact_mod_cast hl) 17

/-- Multiply numerator and denominator separately. This avoids computing
greatest common divisors of the large powered products. -/
private def products (t : Terms) (l u : ℚ) : ℕ × ℕ :=
  t.foldr (fun (w,p) (n,d) =>
    let z := upper l u p
    (z.num.natAbs ^ w * n, z.den ^ w * d)) (1,1)

private theorem numAbs_div_den {r : ℚ} (h : 0 ≤ r) : (r.num.natAbs : ℚ) / r.den = r := by
  rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr h), Rat.num_div_den]

private theorem products_den_pos (t : Terms) (l u : ℚ) : 0 < (products t l u).2 := by
  induction t with
  | nil => exact Nat.zero_lt_one
  | cons head ts ih =>
    rcases head with ⟨w,p⟩
    exact Nat.mul_pos (Nat.pow_pos (upper l u p).den_pos) ih

private theorem products_ratio (t : Terms) (l u : ℚ) :
    ((products t l u).1 : ℚ) / (products t l u).2 = upperProduct t l u := by
  induction t with
  | nil => norm_num [products, upperProduct]
  | cons head ts ih =>
    rcases head with ⟨w,p⟩
    let z := upper l u p
    have hz : 0 ≤ z := (abs_nonneg _).trans (le_max_left _ _)
    change (↑(z.num.natAbs^w*(products ts l u).1) : ℚ) /
      ↑(z.den^w*(products ts l u).2) = z^w * upperProduct ts l u
    push_cast
    rw [mul_div_mul_comm, ← div_pow, numAbs_div_den hz, ih]

private def passes (t : Terms) (q l u : ℚ) : Bool :=
  let v := products t l u
  let z := q*expPoly l
  decide (v.1*z.den^1000 ≤ z.num.natAbs^1000*v.2)

private theorem passes_sound {t : Terms} {q l u : ℚ}
    (hq : 0 ≤ q) (hl : 0 ≤ l) (h : passes t q l u = true) :
    upperProduct t l u ≤ (q*expPoly l)^1000 := by
  let v := products t l u
  let z := q*expPoly l
  have hc : v.1*z.den^1000 ≤ z.num.natAbs^1000*v.2 := of_decide_eq_true h
  have hz : 0 ≤ z := mul_nonneg hq (sum_nonneg fun _ _ => by positivity)
  have he : z = (z.num.natAbs : ℚ)/z.den := (numAbs_div_den hz).symm
  change upperProduct t l u ≤ z^1000
  rw [← products_ratio]
  change (v.1:ℚ) / v.2 ≤ z^1000
  conv_rhs => rw [he, div_pow]
  apply (div_le_div_iff₀ (by exact_mod_cast products_den_pos t l u)
    (pow_pos (by exact_mod_cast z.den_pos) _)).2
  exact_mod_cast hc

def covers (t : Terms) (q : ℚ) (l u : ℚ) : ℕ → Bool
  | 0 => passes t q l u
  | n+1 => if passes t q l u then true else
    covers t q l ((l+u)/2) n && covers t q ((l+u)/2) u n

theorem covers_join {t : Terms} {q l m u : ℚ} {n : ℕ} (hm : m = (l+u)/2)
    (h₁ : covers t q l m n = true) (h₂ : covers t q m u n = true) :
    covers t q l u (n+1) = true := by
  subst m
  simp [covers, h₁, h₂]

private theorem cell_sound {q c : ℚ} {t : Terms} (hq : 0 ≤ q) (hc : (q:ℝ) ≤ exp (-(c:ℝ)))
    {l u : ℚ} (hl : 0 ≤ l) {x : ℝ} (hx : (l:ℝ) ≤ x) (hu : x ≤ u)
    (hcell : upperProduct t l u ≤ (q*expPoly l)^1000) :
      product t x ≤ exp (1000*(x-c)) := by
    have hpoly : 0 ≤ expPoly l := by
      unfold expPoly
      exact sum_nonneg (fun _ _ => by positivity)
    have hm : (q:ℝ) * (expPoly l : ℝ) ≤ exp (x-c) := by
      rw [sub_eq_add_neg, exp_add, mul_comm (exp x)]
      exact mul_le_mul hc ((expPoly_le hl).trans (exp_le_exp.mpr hx))
        (by exact_mod_cast hpoly) (exp_pos _).le
    calc product t x ≤ (upperProduct t l u : ℝ) := encloses_product hl hx hu _
      _ ≤ ((q:ℝ) * (expPoly l : ℝ))^1000 := by exact_mod_cast hcell
      _ ≤ (exp (x-c))^1000 := pow_le_pow_left₀ (by exact_mod_cast mul_nonneg hq hpoly) hm _
      _ = exp (1000*(x-c)) := by rw [← exp_nat_mul]; norm_num

theorem covers_sound {q c : ℚ} {t : Terms} (hq : 0 ≤ q) (hc : (q:ℝ) ≤ exp (-(c:ℝ)))
    (n : ℕ) {l u : ℚ} (hl : 0 ≤ l) (h : covers t q l u n = true)
    {x : ℝ} (hx : (l:ℝ) ≤ x) (hu : x ≤ u) : product t x ≤ exp (1000*(x-c)) := by
  induction n generalizing l u with
  | zero => exact cell_sound hq hc hl hx hu (passes_sound hq hl h)
  | succ n ih =>
    simp only [covers] at h
    split at h
    · exact cell_sound hq hc hl hx hu (passes_sound hq hl ‹_›)
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      by_cases hh : x ≤ (↑((l+u)/2 : ℚ) : ℝ)
      · exact ih hl h₁ hx hh
      · have hlu : l ≤ u := by exact_mod_cast hx.trans hu
        exact ih (by linarith : 0 ≤ (l+u)/2) h₂ (le_of_not_ge hh) hu

private def coefficientMass (p : List ℤ) := (p.map Int.natAbs).sum

private def mass (t : Terms) := (t.map fun (w,p) => coefficientMass p ^ w).prod

private def exponent (t : Terms) := (t.map fun (w,p) => p.length*w).sum

private theorem poly_growth (p : List ℤ) (x : ℝ) (hx : 1 ≤ x) :
    |poly p x| ≤ coefficientMass p * x^p.length := by
  induction p with
  | nil => simp [poly, coefficientMass]
  | cons a p ih =>
    change |(a:ℝ) + x*poly p x| ≤ _
    have hxa := mul_le_mul_of_nonneg_left (show 1 ≤ x^(p.length+1) from one_le_pow₀ hx) (abs_nonneg (a:ℝ))
    have hxp := mul_le_mul_of_nonneg_left ih (zero_le_one.trans hx)
    have hsum := abs_add_le (a:ℝ) (x*poly p x)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hx)] at hsum
    simp only [coefficientMass, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_natAbs,
      Int.cast_abs, List.length_cons] at *
    rw [pow_succ] at hxa ⊢
    linarith only [hsum, hxa, hxp]

private theorem product_growth (t : Terms) (x : ℝ) (hx : 1 ≤ x) :
    product t x ≤ mass t * x^exponent t := by
  induction t with
  | nil => simp [product, mass, exponent]
  | cons head ts ih =>
    rcases head with ⟨w,p⟩
    change |poly p x|^w * product ts x ≤ (↑(coefficientMass p ^ w * mass ts) : ℝ) *
      x^(p.length*w + exponent ts)
    calc _ ≤ (coefficientMass p * x^p.length)^w * (mass ts * x^exponent ts) := by
              exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (poly_growth p x hx) w)
                ih (product_nonneg ts x) (pow_nonneg (mul_nonneg (by positivity)
                  (pow_nonneg (zero_le_one.trans hx) _)) _)
         _ = _ := by push_cast; rw [pow_add, pow_mul, mul_pow]; ring

theorem large {t : Terms} {q c : ℚ} (hq : 0 ≤ q) (hc : (q:ℝ) ≤ exp (-(c:ℝ)))
    (hdeg : exponent t ≤ 16*1000)
    (hbase : (mass t : ℚ)*32^exponent t ≤ (q*(32^16/((16:ℕ).factorial : ℚ)))^1000)
    {x : ℝ} (hx : 32 ≤ x) : product t x ≤ exp (1000*(x-c)) := by
  let v := x/32
  have hv : 1 ≤ v := by dsimp [v]; linarith
  have hsplit : 32*v = x := by dsimp [v]; ring
  have hbase' : (mass t : ℝ)*32^exponent t ≤ (q*(32^16/((16:ℕ).factorial : ℝ)))^1000 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hbase
    push_cast at hh
    exact hh
  have hm : (q:ℝ)*(x^16/((16:ℕ).factorial : ℝ)) ≤ exp (x-c) := by
    rw [sub_eq_add_neg, exp_add, mul_comm (exp x)]
    exact mul_le_mul hc (Real.pow_div_factorial_le_exp (x := x) (by linarith) 16) (by positivity) (exp_pos _).le
  have hv0 := zero_le_one.trans hv
  have hx0 : 0 ≤ x := by linarith
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hprod : (q*(32^16/((16:ℕ).factorial : ℝ)))*v^16 =
      q*(x^16/((16:ℕ).factorial : ℝ)) := by rw [← hsplit, mul_pow]; ring
  calc product t x ≤ mass t * x^exponent t := product_growth t x (by linarith)
    _ = (mass t * 32^exponent t) * v^exponent t := by rw [← hsplit, mul_pow]; ring
    _ ≤ (q*(32^16/((16:ℕ).factorial : ℝ)))^1000 * v^(16*1000) :=
      mul_le_mul hbase' (pow_le_pow_right₀ hv hdeg) (by positivity) (by positivity)
    _ = (q*(x^16/((16:ℕ).factorial : ℝ)))^1000 := by
      rw [pow_mul v, ← mul_pow, hprod]
    _ ≤ (exp (x-c))^1000 := pow_le_pow_left₀ (by positivity) hm _
    _ = exp (1000*(x-c)) := by rw [← exp_nat_mul]; norm_num

theorem real_scale : (17817 / 100000 : ℝ) ≤ exp (-(1725 / 1000 : ℝ)) := by
  have h := sum_le_exp_of_nonneg (show 0 ≤ (11/40 : ℝ) by norm_num) 7
  norm_num [sum_range_succ, Nat.factorial] at h
  have hu := (sq_lt_sq₀ (exp_pos 1).le (by norm_num)).mpr exp_one_lt_d9
  rw [show -(1725/1000 : ℝ) = 11/40 - (1+1) by norm_num, exp_sub, exp_add,
    le_div_iff₀ (by positivity)]
  linarith

theorem complex_scale : (140494 / 100000 : ℝ) ≤ exp (340 / 1000 : ℝ) := by
  have h := sum_le_exp_of_nonneg (show 0 ≤ (340/1000 : ℝ) by norm_num) 7
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

end Dobrowolski.Auxiliary
