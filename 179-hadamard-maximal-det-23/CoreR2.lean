import Std

/-! Four algebraic steps of the proof, with cleared common denominators.
    These lemmas use only Lean's standard library. -/
namespace MaxDet

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

private theorem prod_bound (x y a : Int) (s : x+y ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*x*y ≤ a^2 := by
  have p := Int.mul_nonneg (show 0 ≤ a-(x+y) by omega)
    (show 0 ≤ a+(x+y) by omega)
  have q := square_nonneg (x-y)
  grind

/-- Here x/d and y/d are the Schur diagonals and t/d the off-diagonal.
    If neither clone improves, the determinant is below 396. -/
theorem failed_clone (x y t d : Int) (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (diff : 16*d ≤ 23*(40*d-x-y+2*t))
    (left : 40*d*x-400*d^2 ≤ x*y-t^2)
    (right : 40*d*y-400*d^2 ≤ x*y-t^2) :
    529*(x*y-t^2) ≤ 207936*d^2 := by
  have q := square_nonneg (x-y)
  have h : 0 ≤ (40*d-x-y-2*t)*(40*d-x-y+2*t) := by grind
  have r : 0 ≤ 40*d-x-y-2*t := by
    have pos : 0 < 40*d-x-y+2*t := by omega
    exact Int.le_of_mul_le_mul_right (by simpa using h) pos
  have b := prod_bound (23*x) (23*y) (912*d) (by omega) (by omega) (by omega)
  have m := square_nonneg t
  grind

/-- t/d is |z-c|-5. This is the strengthened inward recurrence. -/
theorem inward (x y t d : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 5*x+5*y ≤ 224*d+10*t) :
    87*(25*(x*y-(d+t)^2)-9309*d^2) ≥
    107*(25*(x*y-(5*d+t)^2)-9309*d^2) := by
  have f := prod_bound (5*x) (5*y) (224*d+10*t) h (by omega) (by omega)
  grind

/-- Bound obtained by keeping a largest principal minor omitting two rows. -/
theorem two_rows (d k e f T : Nat) (hk : 0 < k)
    (left : e*k ≤ d*d) (right : f*k ≤ d*d) (goal : T*d < e*f) :
    T*k^2 < d^3 := by
  have a := Nat.mul_lt_mul_of_pos_right goal (Nat.pow_pos (n:=2) hk)
  have b := Nat.mul_le_mul left right
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  grind

/-- Propagate the strictly necessary bound back by one greedy deletion. -/
theorem greedy_prefix (d k e T r : Nat) (hk : 0 < k) (choice : e*k ≤ d*d)
    (goal : T*d^r < e^(r+1)) : T*k^(r+1) < d^(r+2) := by
  have a := Nat.mul_lt_mul_of_pos_right goal (Nat.pow_pos (n:=r+1) hk)
  have b := Nat.pow_le_pow_left choice (r+1)
  rw [Nat.mul_pow, Nat.mul_pow] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=d^r)
  rw [Nat.pow_succ d (r+1), Nat.pow_succ d r]
  rw [Nat.pow_succ d r] at b
  grind

end MaxDet
