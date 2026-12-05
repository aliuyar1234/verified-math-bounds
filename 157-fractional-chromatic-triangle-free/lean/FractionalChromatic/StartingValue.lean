import FractionalChromatic.QuadratureCore
import FractionalChromatic.GridKernel
import FractionalChromatic.PathRemainder

namespace FractionalChromatic.Quadrature
open Kernel

private theorem combine {r R c u f D : Rat} (h : r*D = u)
    (h' : (R+c*f)*D = u) (hne : D ≠ 0) : r = R+c*f := by
  have := Rat.mul_inv_cancel D hne
  grind

/-- Homogenization of one point of the starting kernel, prior to summation. -/
private theorem homogenize (d N j t m T : Rat) (hN : 0 < N) (hm : 0 < m)
    (hjt : t*N = j) (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 1 < d) :
    let a := N+(d-1)*j
    let b := N+(d-2)*j
    (N-j)*(m*a*b+d*(d-1)*T*j*j) / (m*a*a*b) =
      term d t + (d*(d-1)*(T/m))*remainder d 1 t := by
  intro a b
  have da := den_pos (show 0 < d by grind) ht ht'
  have db := den_pos (show 0 < d-1 by grind) ht ht'
  have Ea : den d t * N = a := by unfold den a; grind only
  have Eb : den (d-1) t * N = b := by unfold den b; grind only
  have pa : 0 < a := Ea ▸ Rat.mul_pos da hN
  have pb : 0 < b := Eb ▸ Rat.mul_pos db hN
  have nz := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hm pa) pa) pb)
  have f : term d t * den d t = 1-t := Rat.div_mul_cancel (Rat.ne_of_gt da)
  have g : remainder d 1 t * ((den d t)^2 * den (d-1) t) = (1-t)*t^2 := by
    have := remainder_identity (x := d) (r := 1) (t := t) (Rat.ne_of_gt da) (Rat.ne_of_gt db)
    simpa [remainder, Rat.pow_succ] using this
  have E := Rat.div_mul_cancel (a := T) (Rat.ne_of_gt hm)
  apply combine (Rat.div_mul_cancel nz) _ nz
  rw [← Ea, ← Eb, ← hjt]
  have first : term d t*(m*(den d t*N)*(den d t*N)*(den (d-1) t*N)) =
      (N-t*N)*(m*(den d t*N)*(den (d-1) t*N)) := by
    calc
      _ = (term d t*den d t)*(m*den d t*den (d-1) t*N^3) := by grind only
      _ = _ := by rw [f]; grind only
  have second : (d*(d-1)*(T/m)*remainder d 1 t)*(m*(den d t*N)*(den d t*N)*(den (d-1) t*N)) =
      (N-t*N)*(d*(d-1)*T*(t*N)*(t*N)) := by
    calc
      _ = (remainder d 1 t*((den d t)^2*den (d-1) t))*((T/m)*m)*(d*(d-1)*N^3) := by grind only
      _ = _ := by rw [g, E]; grind only
  rw [Rat.add_mul, first, second]
  grind only

theorem summand_eq {d N j : Nat} (hd : 2 ≤ d) (hN : 0 < N) (hj : j ≤ N)
    (hm : 0 < Moment.rootDen d) :
    summand d N j = term d (knot N j) +
      ((d : Rat)*(d-1)*Moment.root d)*remainder d 1 (knot N j) := by
  have dd : (1 : Rat) < d := Rat.natCast_lt_natCast.mpr hd
  have nn : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hN
  have mm : (0 : Rat) < Moment.rootDen d := Rat.natCast_lt_natCast.mpr hm
  have ej : knot N j * (N : Rat) = j := Rat.div_mul_cancel (Rat.ne_of_gt nn)
  have hjr : (j : Rat) ≤ N := Rat.natCast_le_natCast.mpr hj
  have hjz : (0 : Rat) ≤ j := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hz : 0 ≤ knot N j := Rat.le_of_mul_le_mul_right (by rw [ej, Rat.zero_mul]; exact hjz) nn
  have ho : knot N j ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [ej, Rat.one_mul]; exact hjr) nn
  have E := homogenize d N j (knot N j) (Moment.rootDen d) (Moment.rootNum d) nn mm ej hz ho dd
  have ed (l : Nat) (hl : l ≤ d) : ((d-l : Nat) : Rat) = (d : Rat)-l := by
    have h := Rat.natCast_add (d-l) l
    rw [Nat.sub_add_cancel hl] at h; grind
  simp only [summand, numer, denom, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub,
    Rat.intCast_natCast, Rat.natCast_mul, ed 1 (by omega), ed 2 hd, Moment.root]
  exact E

theorem starting_value {d N : Nat} (hd : 2 ≤ d) (hN : 0 < N) (hm : 0 < Moment.rootDen d) :
    RSum d N = g N d + ((d : Rat)*(d-1)*Moment.root d) *
      (g N (d-1) - g N d + gSlope N d) := by
  let c := (d : Rat)*(d-1)*Moment.root d
  let u j := term d (knot N j)
  let v j := term ((d : Rat)-1) (knot N j)
  let s j := slope d (knot N j)
  have terms (j : Nat) (hj : j ≤ N) : summand d N j = u j + c*(v j-u j+s j) := by
    simpa only [remainder, Rat.one_mul] using summand_eq hd hN hj hm
  have summed (j : Nat) (hj : j ≤ N) :
      sumTo (summand d N) j = sumTo u j + c*(sumTo v j - sumTo u j + sumTo s j) := by
    induction j with
    | zero => simp [sumTo]; grind
    | succ j ih =>
      simp only [sumTo, terms _ hj, ih (by omega)]
      grind only
  change sumTo (summand d N) N / (N : Rat) =
    sumTo u N / N + c*(sumTo v N/N - sumTo u N/N + sumTo s N/N)
  rw [summed _ (Nat.le_refl _)]
  simp only [Rat.div_def]
  grind only

end FractionalChromatic.Quadrature
