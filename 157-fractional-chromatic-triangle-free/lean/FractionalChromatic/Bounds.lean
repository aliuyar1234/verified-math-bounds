import FractionalChromatic.Ascent
import FractionalChromatic.Quadrature
import FractionalChromatic.StartingValue
import FractionalChromatic.Regularization

namespace FractionalChromatic
open Kernel Quadrature

private theorem to_integer {p q W I : Nat} {C : Rat} (hp : 0 < p) (h : (q : Rat)/p < C)
    (bound : C*(W : Rat) ≤ (I : Rat)) : q*W ≤ p*I := by
  have pos := Rat.natCast_lt_natCast.mpr hp
  have f := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) (Rat.natCast_nonneg (a := W))
  have g := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans f bound) (Rat.le_of_lt pos)
  have e := Rat.div_mul_cancel (a := (q : Rat)) (Rat.ne_of_gt pos)
  have eqn : (p : Rat)*(((q : Rat)/p)*W) = (q : Rat)*W := by
    calc
      _ = (((q : Rat)/p)*p)*W := by grind only
      _ = _ := by rw [e]
  rw [eqn] at g
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_mul] using g)

theorem weighted_from_grid {d N p q : Nat} (hd : 4 ≤ d) (hN : 0 < N) (hp : 0 < p)
    (grid : (q : Rat)/p < RSum d N) {n : Nat} (G : SimpleGraph n) (ht : TriangleFree G)
    (cap : ∀ i, degree G i ≤ d) (w : Fin n → Nat) :
    ∃ I, I.Nodup ∧ IsIndep G I ∧ p*weightSum w I ≥ q*weightSum w (List.finRange n) := by
  apply weighted_regular_reduction (p := p) (q := q) _ G ht cap w
  intro m H tri reg w'
  obtain ⟨I,hn,hi,win⟩ := regular_weighted_start H hd hN reg tri w'
  refine ⟨I,hn,hi,?_⟩
  have posDen := (Moment.row_shape (d := d) (by omega) 24 (by decide)).1
  have ev := starting_value (d := d) (N := N) (by omega) hN posDen
  have coef : RSum d N = g N d + ((d : Rat)*(d-1)*Moment.root d)*D N d 1 := by
    simpa only [D,Rat.one_mul] using ev
  rw [← coef, totalWeight_eq] at win
  exact to_integer hp grid win

end FractionalChromatic

open FractionalChromatic in
theorem weighted_indep_triangle_free_deg4 {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ 4) (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      8018 * weightSum w I ≥ 2323 * weightSum w (List.finRange n) :=
  weighted_from_grid (N := Quadrature.mesh) (d := 4) (p := 8018) (q := 2323)
    (by decide) (by decide +kernel) (by decide) Quadrature.degree_four_grid G htf hdeg w

open FractionalChromatic in
theorem weighted_indep_triangle_free_deg5 {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ 5) (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      31899 * weightSum w I ≥ 8240 * weightSum w (List.finRange n) :=
  weighted_from_grid (N := Quadrature.mesh) (d := 5) (p := 31899) (q := 8240)
    (by decide) (by decide +kernel) (by decide) Quadrature.degree_five_grid G htf hdeg w

open FractionalChromatic in
theorem weighted_indep_triangle_free_table {d p q n : Nat} (row : (d,p,q) ∈ Quadrature.table)
    (G : SimpleGraph n) (htf : TriangleFree G) (hdeg : ∀ v : Fin n, degree G v ≤ d)
    (w : Fin n → Nat) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧
      p * weightSum w I ≥ q * weightSum w (List.finRange n) := by
  have ok : Quadrature.table.all (fun r => decide (4 ≤ r.1 ∧ 0 < r.2.1)) = true := by decide
  have h := (List.all_eq_true (l := Quadrature.table)
    (p := fun r => decide (4 ≤ r.1 ∧ 0 < r.2.1))).mp ok (d,p,q) row
  have ⟨hd,hp⟩ := of_decide_eq_true h
  exact weighted_from_grid (N := Quadrature.mesh) hd (by decide +kernel) hp
    (Quadrature.degree_table_grid d p q row) G htf hdeg w

theorem degree_four_strict_threshold : (8018 : Rat)/2323 < 7/2 := by decide +kernel
