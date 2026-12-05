import FractionalChromatic.Kernel
import FractionalChromatic.FiniteSum

namespace FractionalChromatic.Kernel

def knot (N i : Nat) : Rat := (i : Rat) / N
def g (N : Nat) (x : Rat) := sumTo (fun i => term x (knot N i)) N / (N : Rat)
def gSlope (N : Nat) (x : Rat) := sumTo (fun i => slope x (knot N i)) N / (N : Rat)

theorem knot_range {N i : Nat} (hN : 0 < N) (hi : i ≤ N) :
    0 ≤ knot N i ∧ knot N i ≤ 1 := by
  have hn : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hN
  have h := Rat.div_mul_cancel (a := (i : Rat)) (Rat.ne_of_gt hn)
  have hlo : (0 : Rat) ≤ i := Rat.natCast_le_natCast.mpr (Nat.zero_le i)
  have hhi : (i : Rat) ≤ N := Rat.natCast_le_natCast.mpr hi
  unfold knot
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ hn; grind
  · apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ hn; grind

theorem ode {N : Nat} (hN : 0 < N) {x : Rat} (hx : 0 < x) :
    (1+x)*g N x + x*(x-1)*gSlope N x ≤ 1 := by
  have hn : (0 : Rat) < N := Rat.natCast_lt_natCast.mpr hN
  have nz := Rat.ne_of_gt hn
  have integral (j : Nat) (hj : j ≤ N) :
      sumTo (fun i => K x (knot N i)) j ≤ (N : Rat) * A x (knot N j) := by
    induction j with
    | zero => simp [sumTo, A, knot, Rat.div_def]
    | succ j ih =>
      have prev := ih (by omega)
      have ⟨ha,_⟩ := knot_range hN (show j ≤ N by omega)
      have ⟨_,hb⟩ := knot_range hN hj
      have ha' := Rat.div_mul_cancel (a := (j : Rat)) nz
      have hb' := Rat.div_mul_cancel (a := ((j+1 : Nat) : Rat)) nz
      have inc : (knot N (j+1) - knot N j) * (N : Rat) = 1 := by
        unfold knot; simp only [Rat.natCast_add] at *; grind
      have hab : knot N j ≤ knot N (j+1) := by
        apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ hn; grind
      have h := Rat.mul_le_mul_of_nonneg_right (endpoint_lower hx ha hab hb) (Rat.le_of_lt hn)
      have prod : (knot N (j+1) - knot N j) * K x (knot N (j+1)) * (N : Rat) =
          K x (knot N (j+1)) := by
        calc
          _ = ((knot N (j+1) - knot N j) * (N : Rat)) * K x (knot N (j+1)) := by grind only
          _ = _ := by rw [inc, Rat.one_mul]
      rw [prod] at h
      rw [sumTo]
      grind
  have finalKnot : knot N N = 1 := by
    unfold knot; have := Rat.div_mul_cancel (a := (N : Rat)) nz; grind
  have hA : A x 1 = 1 := by
    unfold A den
    have := Rat.div_mul_cancel (a := 1*(1+x-1)) (show 1-1+1*x ≠ 0 by grind)
    grind
  have total := integral N (Nat.le_refl _)
  rw [finalKnot, hA] at total
  let f i := term x (knot N i)
  let s i := slope x (knot N i)
  have body : sumTo (fun i => (1+x)*f i + x*(x-1)*s i) N =
      sumTo (fun i => K x (knot N i)) N := by
    apply sumTo_congr
    intro i _ hi
    have ⟨a,b⟩ := knot_range hN hi
    exact term_ode (Rat.ne_of_gt (den_pos hx a b))
  have lin := sumTo_linear f s (1+x) (x*(x-1)) N
  rw [body] at lin
  have e₁ := Rat.div_mul_cancel (a := sumTo f N) nz
  have e₂ := Rat.div_mul_cancel (a := sumTo s N) nz
  change (1+x)*(sumTo f N / N) + x*(x-1)*(sumTo s N / N) ≤ 1
  apply Rat.le_of_mul_le_mul_right (c := (N : Rat)) _ hn
  rw [Rat.add_mul, Rat.mul_assoc _ _ (N : Rat), e₁, Rat.mul_assoc _ _ (N : Rat), e₂, lin]
  simpa only [Rat.one_mul, Rat.mul_one] using total

end FractionalChromatic.Kernel
