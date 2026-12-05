import FractionalChromatic.Demands

namespace FractionalChromatic
open TwoHop Kernel

private theorem ode_at_zero {N : Nat} (hN : 0 < N) {x : Rat} (hx : 0 ≤ x) :
    (1+x)*g N x + x*(x-1)*gSlope N x ≤ 1 := by
  by_cases e : x = 0
  · subst x; have := (bounds hN (x := 0) Rat.le_refl).2; grind
  · exact ode hN (by grind)

private theorem cancel_linear (a b x B r S h g' : Rat) (ha : 0 < a) (be : x*a = b)
    (re : r*a = B-a*b) (Be : S*a = B)
    (ode' : (1+x)*h + x*(x-1)*g' ≤ 1) :
    0 ≤ a + g'*(S-x*b) - (a+b)*h - r*g' := by
  have E : S - x*b-r = x*(a-b) := by
    have H := Rat.mul_inv_cancel a (Rat.ne_of_gt ha); grind only
  have H := Rat.mul_le_mul_of_nonneg_right ode' (Rat.le_of_lt ha)
  have key : a + g'*(S-x*b) - (a+b)*h - r*g' =
      a - ((1+x)*h+x*(x-1)*g')*a := by grind only
  rw [key]; grind

private theorem center_delta (G : SimpleGraph n) (N : Nat) (a : Fin n → Rat) {v : Fin n}
    (av : 0 < a v) (z : Fin n) :
    let x := neighbors G a v / a v
    let r := lost G a v z / a v
    demand G N (eraseClosed G a z) v - demand G N a v =
      (if closed G v z then -(g N x) else 0) + (D N x r - r*gSlope N x) := by
  intro x r
  have nz := Rat.ne_of_gt av
  cases hc : closed G v z
  case true =>
    have hv : eraseClosed G a z v = 0 := by simp [eraseClosed, closed_comm G z v, hc]
    simp only [demand, hv, ite_true, nz, ite_false, D, r, x, lost, hc]
    simp [Rat.div_def]; grind
  case false =>
    have hv : eraseClosed G a z v = a v := by simp [eraseClosed, closed_comm G z v, hc]
    have h := after_delete G a v z hc
    have eqn : neighbors G (eraseClosed G a z) v / a v = x-r := by
      unfold x r lost
      simp only [hc, Bool.false_eq_true, ite_false, Rat.div_def]
      grind only
    simp only [demand, hv, nz, ite_false, eqn, D]
    unfold x; grind only

theorem local_gain (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) (ht : TriangleFree G) {a : Fin n → Rat} (cube : InCube a)
    (v : Fin n) :
    pathSum G v (fun y z => a z*(a v*(a y)^2*D N d 1)) ≤
      a v + demandDrift G N a v +
        vsum (fun z => a z*(demand G N (eraseClosed G a z) v - demand G N a v)) := by
  by_cases dead : a v = 0
  · have dh (z : Fin n) : eraseClosed G a z v = 0 := by unfold eraseClosed; split <;> simp [dead]
    have ph : pathSum G v (fun y z => a z*(a v*(a y)^2*D N d 1)) = 0 := by
      unfold pathSum vsum; simp [dead, sumL_const]
    rw [ph]; simp [demandDrift, demand, dead, dh, vsum, Rat.sub_self, sumL_const] <;> grind
  have av : 0 < a v := by have := (cube v).1; grind
  let b := neighbors G a
  let x := b v/a v
  let B := neighbors G (fun y => a y*b y) v
  let r z := lost G a v z / a v
  let g' := gSlope N x
  let h := g N x
  have nz := Rat.ne_of_gt av
  have ratio : x*a v = b v := Rat.div_mul_cancel nz
  have mass := closed_mass G a v
  have commonSum := lost_total G ht a v
  have re : vsum (fun z => a z*r z) * a v = B - a v*b v := by
    have hh : vsum (fun z => a z*r z)*a v = vsum (fun z => a z*lost G a v z) := by
      rw [Rat.mul_comm]; unfold vsum; rw [← sumL_mul]
      apply sumL_congr; intro z _
      have e : r z*a v = lost G a v z := Rat.div_mul_cancel nz
      calc
        _ = a z*(r z*a v) := by grind only
        _ = _ := by rw [e]
    rw [hh]; change vsum _ + a v*b v = B at commonSum; grind
  have xnon : 0 ≤ x := Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul, ratio]; exact neighbor_nonneg G a (fun i => (cube i).1) v) av
  have linear := cancel_linear (a v) (b v) x B (vsum (fun z => a z*r z)) (B/a v)
    h g' av ratio re (Rat.div_mul_cancel nz) (ode_at_zero hN xnon)
  let gain := vsum (fun z => a z*D N x (r z))
  have splitJump :
      vsum (fun z => a z*(demand G N (eraseClosed G a z) v - demand G N a v)) =
        -(a v+b v)*h + gain - vsum (fun z => a z*r z)*g' := by
    calc
      _ = vsum (fun z => (-h)*(if closed G v z then a z else 0)) +
          vsum (fun z => a z*D N x (r z)) + vsum (fun z => (-g')*(a z*r z)) := by
        unfold vsum; rw [← sumL_add, ← sumL_add]
        apply sumL_congr; intro z _
        rw [center_delta G N a av z]
        change a z*((if closed G v z then -h else 0) + (D N x (r z) - r z*g')) = _
        cases closed G v z <;> simp <;> grind only
      _ = _ := by
        unfold gain vsum at *; rw [sumL_mul, sumL_mul, mass]; change _ = -(a v+b v)*h + _ - _
        change (-h)*(a v+b v)+_+_ = _
        grind only
  have paid : pathSum G v (fun y z => a z*(a v*(a y)^2*D N d 1)) ≤ gain := by
    apply sumL_le; intro z _
    have bound := Rat.mul_le_mul_of_nonneg_left (pay_endpoint G hN hd reg cube av z) (cube z).1
    change _ ≤ a z*D N x (r z) at bound
    cases hc : closed G v z
    · simp only [hc, Bool.false_eq_true, ite_false] at bound ⊢
      apply Rat.le_trans _ bound
      unfold vsum
      rw [← sumL_mul]
      apply sumL_le; intro y _
      cases G.adj v y && G.adj z y <;> simp
    · simpa only [hc, ite_true, Rat.mul_zero] using bound
  rw [splitJump]
  change _ ≤ a v + (if a v = 0 then 0 else g'*(B/a v - x*b v)) + _
  rw [ite_eq_right dead]
  grind

end FractionalChromatic
