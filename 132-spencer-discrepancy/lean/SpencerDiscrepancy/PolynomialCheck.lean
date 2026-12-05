import Mathlib.Tactic

/-! Integer Horner certificates for nonnegativity on a dyadically subdivided unit interval. -/

namespace SpencerDiscrepancy.PolynomialCheck

noncomputable def eval : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: cs, x => a + x*eval cs x

def lower : List Int → Int
  | [] => 0
  | a :: cs => a + min 0 (lower cs)

theorem lower_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (cs : List Int) : lower cs ≤ eval cs x := by
  induction cs with
  | nil => simp [eval,lower]
  | cons a cs ih =>
    simp only [eval,lower, Int.cast_add, Int.cast_min, Int.cast_zero]
    apply add_le_add le_rfl
    by_cases h : (0 : ℝ) ≤ lower cs
    · exact (min_le_left _ _).trans (mul_nonneg hx (h.trans ih))
    · have h' := mul_le_mul_of_nonneg_left ih hx
      exact (min_le_right _ _).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx') (le_of_not_ge h |> neg_nonneg.mpr)])

def addPoly : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)::addPoly as bs

theorem eval_add (as bs : List Int) (x : ℝ) :
    eval (addPoly as bs) x = eval as x + eval bs x := by
  induction as generalizing bs with
  | nil => simp [addPoly,eval]
  | cons a as ih => cases bs <;> simp [addPoly,eval,ih] <;> ring

def shift (d : Int) : List Int → List Int
  | [] => []
  | a::cs =>
    let bs := shift d cs
    addPoly [(2 : Int)^(cs.length+1)*a] (addPoly (bs.map (d*·)) (0::bs))

private theorem eval_scale (d : Int) (cs : List Int) (x : ℝ) :
    eval (cs.map (d*·)) x = d * eval cs x := by
  induction cs with
  | nil => simp [eval]
  | cons a cs ih => simp [eval,ih]; ring

theorem eval_shift (d : Int) (cs : List Int) (x : ℝ) :
    eval (shift d cs) x = 2^(cs.length) * eval cs ((x+d)/2) := by
  induction cs with
  | nil => simp [shift,eval]
  | cons a cs ih =>
    simp only [shift,eval_add,eval_scale,eval,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      Int.cast_zero, mul_zero, add_zero, zero_add, ih, List.length_cons, pow_succ]
    ring

def check : Nat → List Int → Bool
  | 0, cs => decide (0 ≤ lower cs)
  | n+1, cs => decide (0 ≤ lower cs) || (check n (shift 0 cs) && check n (shift 1 cs))

theorem sound (n : ℕ) (cs : List Int) (h : check n cs = true) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ eval cs x := by
  induction n generalizing cs x with
  | zero =>
    have hs : 0 ≤ lower cs := of_decide_eq_true h
    exact (show (0 : ℝ) ≤ lower cs by exact_mod_cast hs).trans (lower_le hx hx' cs)
  | succ n ih =>
    obtain h | ⟨hl,hr⟩ := (show 0 ≤ lower cs ∨ check n (shift 0 cs) = true ∧ check n (shift 1 cs) = true by simpa [check] using h)
    · exact (show (0 : ℝ) ≤ lower cs by exact_mod_cast h).trans (lower_le hx hx' cs)
    · by_cases hm : x ≤ 1/2
      · have hb := ih (shift 0 cs) hl (x := 2*x) (by linarith) (by linarith)
        rw [eval_shift] at hb
        have hpos : (0:ℝ) < 2^cs.length := by positivity
        simpa using nonneg_of_mul_nonneg_right hb hpos
      · have hb := ih (shift 1 cs) hr (x := 2*x-1) (by linarith) (by linarith)
        rw [eval_shift] at hb
        have hpos : (0:ℝ) < 2^cs.length := by positivity
        simpa using nonneg_of_mul_nonneg_right hb hpos

end SpencerDiscrepancy.PolynomialCheck
