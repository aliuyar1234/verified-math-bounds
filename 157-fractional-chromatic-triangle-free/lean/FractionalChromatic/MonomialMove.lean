import FractionalChromatic.Monomials
import FractionalChromatic.Move

namespace FractionalChromatic.Paths
open TwoHop

theorem M_pointwise_product {n : Nat} (a r : Fin n → Rat) (m : List (Fin n)) :
    M (fun i => a i*r i) m = M a m*M r m := by
  induction m with
  | nil => simp [M]
  | cons i m ih => simp only [M, ih]; grind only

theorem M_move (G : SimpleGraph n) (d : Nat) (reg : ∀ i, degree G i = d) {a : Fin n → Rat}
    (cube : InCube a) {e : Rat} (he : 0 ≤ e) (m : List (Fin n)) :
    M a m + e*mDrift G d a m ≤ M (move G d a e) m := by
  let b := neighbors G a
  let r (i : Fin n) := (1+e*b i)/(1+e*d)
  have dp : (0 : Rat) ≤ d := Rat.natCast_nonneg
  have ed := Rat.mul_nonneg he dp
  have denom : 0 < 1+e*d := by grind
  have ev i : r i*(1+e*d) = 1+e*b i := Rat.div_mul_cancel (Rat.ne_of_gt denom)
  have bc i : b i ≤ (d : Rat) := reg i ▸ neighbor_cap G cube i
  have bp i : 0 ≤ b i := neighbor_nonneg G a (fun j => (cube j).1) i
  have range (i : Fin n) : 0 ≤ r i ∧ r i ≤ 1 := by
    have low := Rat.mul_nonneg he (bp i)
    have hi := Rat.mul_le_mul_of_nonneg_left (bc i) he
    constructor <;> apply Rat.le_of_mul_le_mul_right (c := 1+e*d) _ denom <;> rw [ev] <;> grind
  have lower (i : Fin n) : 1+e*(b i-d) ≤ r i := by
    have diff : 0 ≤ (d : Rat)-b i := by have := bc i; grind
    have gap := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg he he) dp) diff
    apply Rat.le_of_mul_le_mul_right (c := 1+e*d) _ denom
    rw [ev]; grind
  have all (l : List (Fin n)) : 1+e*(sumL l b - (d : Rat)*l.length) ≤ M r l := by
    induction l with
    | nil => simp [M]; grind
    | cons i l ih =>
      have u := (range i).2
      have pv := M_mono (a := r) (b := fun _ => 1) (fun i => (range i).1) (fun i => (range i).2) l
      rw [M_one] at pv
      have prod := Rat.mul_nonneg (show 0 ≤ 1-r i by grind) (show 0 ≤ 1-M r l by grind)
      have lo := lower i
      simp only [M, sumL_cons, List.length_cons, Rat.natCast_add]; grind
  have funEq : move G d a e = fun i => a i*r i := by
    funext i; simp only [move, r, b, Rat.div_def, Rat.mul_assoc]
  rw [funEq, M_pointwise_product]
  have H := Rat.mul_le_mul_of_nonneg_left (all m) (M_nonneg a (fun i => (cube i).1) m)
  change M a m + e*(M a m*(sumL m b - (d : Rat)*m.length)) ≤ _
  grind

theorem Q_move (G : SimpleGraph n) (d : Nat) (hd : 0 < d) (reg : ∀ i, degree G i = d)
    {a : Fin n → Rat} (cube : InCube a) {e : Rat} (he : 0 ≤ e)
    (k : Nat) (m : List (Fin n)) (hm : 0 < m.length) :
    Q G d (M a) k m + e*Q G d (mDrift G d a) k m ≤ Q G d (M (move G d a e)) k m := by
  have h := Q_mono G d hd (F := fun m => 1*M a m+e*mDrift G d a m)
    (fun l => by rw [Rat.one_mul]; exact M_move G d reg cube he l) k m hm
  rwa [Q_linear, Rat.one_mul] at h

end FractionalChromatic.Paths
