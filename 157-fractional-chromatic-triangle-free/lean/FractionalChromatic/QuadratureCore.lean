import FractionalChromatic.IntPolynomial
import FractionalChromatic.Moment
import FractionalChromatic.FiniteSum

namespace FractionalChromatic.Quadrature
open IntPolynomial

/-- Homogenized rational summand at t = j/N. -/
def numer (d : Nat) (N j : Int) : Int :=
  let a := N + ((d-1 : Nat) : Int)*j
  let b := N + ((d-2 : Nat) : Int)*j
  (N-j) * ((Moment.rootDen d : Int)*a*b +
    ((d*(d-1)*Moment.rootNum d : Nat) : Int)*j*j)

def denom (d : Nat) (N j : Int) : Int :=
  let a := N + ((d-1 : Nat) : Int)*j
  let b := N + ((d-2 : Nat) : Int)*j
  (Moment.rootDen d : Int)*a*a*b

def summand (d N j : Nat) : Rat :=
  (numer d N j : Rat) / (denom d N j : Rat)

def RSum (d N : Nat) : Rat := sumTo (summand d N) N / (N : Rat)

private def polys (d : Nat) (N center : Int) : Poly × Poly :=
  let j := [center, 1]
  let a := add [N] (scale (d-1 : Nat) j)
  let b := add [N] (scale (d-2 : Nat) j)
  (mul (add [N] (scale (-1) j)) (add (scale (Moment.rootDen d) (mul a b))
    (scale ((d*(d-1)*Moment.rootNum d : Nat) : Int) (mul j j))),
   scale (Moment.rootDen d) (mul a (mul a b)))

private theorem eval_polys (d : Nat) (N c z : Int) :
    eval (polys d N c).1 z = numer d N (c+z) ∧
    eval (polys d N c).2 z = denom d N (c+z) := by
  simp [polys, eval, numer, denom]
  grind

def pieces := 24
def halfWidth := 2^36
def mesh := 2 * halfWidth * pieces
private def order := 15
private def precision : Int := 10^18
private def unit : Int := precision * (halfWidth : Int)^order

/-- Fixed-point Taylor coefficients for the local rational function.
    All rounding, including truncation, is covered by the final interval test. -/
private def coefficients (p q : Poly) (s : Int) : Nat → List Int
  | 0 => []
  | i+1 =>
    let prev := coefficients p q s i
    let a := prev[0]?.getD 0
    let b := prev[1]?.getD 0
    let c := prev[2]?.getD 0
    ((s * p[i]?.getD 0 - (q[1]?.getD 0)*a - (q[2]?.getD 0)*b - (q[3]?.getD 0)*c)
      / (q[0]?.getD 0)) :: prev

/-- Integer coefficients of a local primitive in z = j minus the block midpoint. -/
def primitive (d i : Nat) : Poly :=
  let (p,q) := polys d (2*pieces) (2*i+1)
  let cs := (coefficients p q precision (order+1)).reverse
  let slack : Int := if d ≤ 5 then 10^8 else 10^11
  0 :: cs.zipIdx.map fun (c, l) =>
    ((c - (if l = 0 then slack else 0)) / (l+1 : Nat)) * (halfWidth : Int)^(order-l)

private def offset (i : Nat) := (2*halfWidth)*i
private def center (i : Nat) := offset i + halfWidth

private def residual (d i : Nat) : Poly :=
  let (p,q) := polys d mesh (center i)
  let F := primitive d i
  add (scale unit p) (scale (-1) (mul q (add F (scale (-1) (shift (-1) F)))))

def gain (d i : Nat) : Int :=
  eval (primitive d i) halfWidth - eval (primitive d i) (-(halfWidth : Int))

def netGain (d : Nat) := ((List.range pieces).map (gain d)).sum

def passes (d p q : Nat) : Bool :=
  (List.range pieces).all (fun i => checkNonneg halfWidth (residual d i)) &&
    decide (0 < Moment.rootDen d) &&
    decide ((q : Int) * mesh * unit < (p : Int) * netGain d)

def table : List (Nat × Nat × Nat) :=
  [(4,34516,10000), (5,38713,10000), (6,42674,10000), (7,46454,10000),
   (8,50087,10000), (9,53600,10000), (10,57010,10000), (11,60332,10000),
   (12,63577,10000), (13,66754,10000), (14,69870,10000), (15,72931,10000),
   (16,75942,10000)]

private theorem denom_pos {d : Nat} (hd : 0 < Moment.rootDen d) (j : Nat) :
    0 < denom d mesh j := by
  have hm : (0 : Int) < (mesh : Int) := by decide +kernel
  have ha := Int.mul_nonneg (Int.natCast_nonneg (d-1)) (Int.natCast_nonneg j)
  have hb := Int.mul_nonneg (Int.natCast_nonneg (d-2)) (Int.natCast_nonneg j)
  unfold denom
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)

private theorem step_bound {d i : Nat} (hc : checkNonneg halfWidth (residual d i))
    (hd : 0 < Moment.rootDen d) (j : Nat) (z : Int)
    (hj : (j : Int) = (center i : Int) + z) (hz : z.natAbs ≤ halfWidth) :
    ((eval (primitive d i) z - eval (primitive d i) (z-1) : Int) : Rat) ≤
      (unit : Rat) * summand d mesh j := by
  have h := nonneg_of_check hc z hz
  obtain ⟨hp, hq⟩ := eval_polys d mesh (center i) z
  simp only [residual, eval_add, eval_scale, eval_mul, eval_shift, hp, hq, ← hj] at h
  have hi : (eval (primitive d i) z - eval (primitive d i) (z-1)) * denom d mesh j ≤
      unit * numer d mesh j := by grind
  have hr := Rat.intCast_le_intCast.mpr hi
  have pos := Rat.intCast_lt_intCast.mpr (denom_pos hd j)
  have hdiv := Rat.div_mul_cancel (a := (numer d mesh j : Rat))
    (Rat.ne_of_gt (show 0 < (denom d mesh j : Rat) from pos))
  apply Rat.le_of_mul_le_mul_right (c := (denom d mesh j : Rat)) _ pos
  simp only [Rat.intCast_mul] at hr
  unfold summand
  rw [Rat.mul_assoc, hdiv]
  exact hr

private theorem extend_block {x y base a b c u : Rat}
    (prev : x - base ≤ u*(a-b)) (h : y-x ≤ u*c) :
    y-base ≤ u*((a+c)-b) := by grind

private theorem join_blocks {a b c u s : Rat} (h : a ≤ u*b) (h' : s ≤ u*(c-b)) :
    a + s ≤ u*c := by grind

private theorem sum_block {d i : Nat} (hc : checkNonneg halfWidth (residual d i))
    (hd : 0 < Moment.rootDen d) :
    (gain d i : Rat) ≤ (unit : Rat) * (sumTo (summand d mesh) (offset (i+1)) -
      sumTo (summand d mesh) (offset i)) := by
  let f := summand d mesh
  have aux (r : Nat) (hr : r ≤ 2*halfWidth) :
      ((eval (primitive d i) ((r : Int)-halfWidth) -
        eval (primitive d i) (-(halfWidth : Int)) : Int) : Rat) ≤
        (unit : Rat) * (sumTo f (offset i + r) - sumTo f (offset i)) := by
    induction r with
    | zero => simp [Int.zero_sub] <;> grind
    | succ r ih =>
      have prev := ih (by omega)
      let z : Int := (r : Int) + 1 - halfWidth
      have hz : z.natAbs ≤ halfWidth := by unfold z; omega
      have hj : ((offset i+r+1 : Nat) : Int) = (center i : Int) + z := by
        unfold center z; omega
      have h := step_bound hc hd (offset i+r+1) z hj hz
      have he : z-1 = (r : Int)-halfWidth := by unfold z; omega
      rw [he] at h
      simp only [Rat.intCast_sub] at h prev ⊢
      change _ ≤ (unit : Rat) * ((sumTo f (offset i+r) + f (offset i+r+1)) - _)
      change _ ≤ (unit : Rat) * f (offset i+r+1) at h
      have ez : ((r+1 : Nat) : Int) - halfWidth = z := by unfold z; omega
      rw [ez]
      exact extend_block prev h
  have he : offset (i+1) = offset i + 2*halfWidth := by simp [offset, Nat.mul_succ]
  have hx : ((2*halfWidth : Nat) : Int) - halfWidth = halfWidth := by omega
  simpa only [gain, he, hx] using aux (2*halfWidth) (Nat.le_refl _)

private theorem quotient_bound (q p m u v s : Rat) (hp : 0 < p) (hm : 0 < m)
    (hu : 0 < u) (strict : q*m*u < p*v) (low : v ≤ u*s) : q/p < s/m := by
  have prod := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt hp)
  have st : q*m*u < p*(u*s) := by grind
  rw [Rat.mul_comm u s, ← Rat.mul_assoc] at st
  have result := Rat.lt_of_mul_lt_mul_right st (Rat.le_of_lt hu)
  apply (Rat.div_lt_iff hp).mpr
  apply Rat.lt_of_mul_lt_mul_right (c := m) _ (Rat.le_of_lt hm)
  rw [Rat.mul_comm (s/m) p, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hm)]
  exact result

theorem RSum_gt_of_passes {d p q : Nat} (h : passes d p q) (hp : 0 < p) :
    (q : Rat) / p < RSum d mesh := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hc, hd⟩, hstrict⟩ := h
  have all_blocks (i : Nat) (hi : i ≤ pieces) :
      ((((List.range i).map (gain d)).sum : Int) : Rat) ≤
        (unit : Rat) * sumTo (summand d mesh) (offset i) := by
    induction i with
    | zero => simp [offset, sumTo] <;> grind
    | succ i ih =>
      have prev := ih (by omega)
      have next := sum_block (hc i (by omega)) hd
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero, Rat.intCast_add]
      exact join_blocks prev next
  have low : (netGain d : Rat) ≤ (unit : Rat) * sumTo (summand d mesh) mesh :=
    all_blocks pieces (Nat.le_refl _)
  have hunit : (0 : Rat) < (unit : Rat) := by decide +kernel
  have hmesh : (0 : Rat) < (mesh : Rat) := by decide +kernel
  have hpos : (0 : Rat) < (p : Rat) := Rat.natCast_lt_natCast.mpr hp
  have strict := Rat.intCast_lt_intCast.mpr hstrict
  simp only [Rat.intCast_mul, Rat.intCast_natCast] at strict
  exact quotient_bound _ _ _ _ _ _ hpos hmesh hunit strict low

end FractionalChromatic.Quadrature
