import FractionalChromatic.PathCounts
import FractionalChromatic.MomentBounds

namespace FractionalChromatic.Paths

def Q (G : SimpleGraph n) (d : Nat) (F : List (Fin n) → Rat) :
    Nat → List (Fin n) → Rat
  | 0, _ => 0
  | fuel+1, m => (F m + vsum (fun j => charge G m j * Q G d F fuel (j::m))) /
      ((d : Rat)*m.length)

theorem Q_linear (G : SimpleGraph n) (d : Nat) (F H : List (Fin n) → Rat)
    (a b : Rat) (k : Nat) (m : List (Fin n)) :
    Q G d (fun m => a*F m + b*H m) k m = a*Q G d F k m + b*Q G d H k m := by
  induction k generalizing m with
  | zero => simp [Q]; grind
  | succ k ih =>
    simp only [Q, ih]
    have eqn : vsum (fun j => charge G m j*(a*Q G d F k (j::m)+b*Q G d H k (j::m))) =
        a*vsum (fun j => charge G m j*Q G d F k (j::m)) +
        b*vsum (fun j => charge G m j*Q G d H k (j::m)) := by
      unfold vsum; rw [← sumL_mul, ← sumL_mul, ← sumL_add]
      apply sumL_congr; intro j _; grind only
    rw [eqn]; simp only [Rat.div_def]; grind only

theorem Q_nonneg (G : SimpleGraph n) (d : Nat) (hd : 0 < d) (F : List (Fin n) → Rat)
    (hF : ∀ l, 0 ≤ F l) (k : Nat) (m : List (Fin n)) (hm : 0 < m.length) :
    0 ≤ Q G d F k m := by
  induction k generalizing m with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have pos := Rat.mul_pos (Rat.natCast_lt_natCast.mpr hd) (Rat.natCast_lt_natCast.mpr hm)
    have H := sumL_nonneg (List.finRange n) (fun j _ =>
      Rat.mul_nonneg (show 0 ≤ charge G m j from Rat.natCast_nonneg)
        (ih (j::m) (by simp)))
    unfold Q
    apply Rat.le_of_mul_le_mul_right (c := (d : Rat) * m.length) _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.zero_mul]
    change 0 ≤ vsum _ at H; have := hF m; grind

/-- Descending induction for the compensation polynomial, equation (5). -/
theorem discharge (G : SimpleGraph n) (d : Nat) (hd : 0 < d)
    (M L : List (Fin n) → Rat) (nonneg : ∀ m, 0 ≤ M m)
    (rule : ∀ m, L m = -((d : Rat)*m.length)*M m +
      vsum (fun j => charge G m j*M (j::m))) (k : Nat) (m : List (Fin n)) (hm : 0 < m.length) :
    -(M m) ≤ Q G d L k m := by
  induction k generalizing m with
  | zero => have := nonneg m; unfold Q; grind
  | succ k ih =>
    have parts := sumL_le (List.finRange n) (fun j _ =>
      Rat.mul_le_mul_of_nonneg_left (ih (j::m) (by simp)) (show 0 ≤ charge G m j from Rat.natCast_nonneg))
    have lhs : vsum (fun j => charge G m j*(-M (j::m))) =
               -vsum (fun j => charge G m j*M (j::m)) := by
      unfold vsum
      calc
        _ = sumL (List.finRange n) (fun j => (-1)*(charge G m j*M (j::m))) := by
          apply sumL_congr; intro j _; grind only
        _ = _ := by rw [sumL_mul]; grind only
    change vsum _ ≤ vsum _ at parts
    rw [lhs] at parts
    have pos := Rat.mul_pos (Rat.natCast_lt_natCast.mpr hd) (Rat.natCast_lt_natCast.mpr hm)
    unfold Q
    apply Rat.le_of_mul_le_mul_right (c := (d : Rat)*m.length) _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos), rule]
    grind

private theorem split_sum (G : SimpleGraph n) (m S : List (Fin n)) (hS : S.Nodup)
    (a b : Rat) :
    vsum (fun j => charge G m j * (if j ∈ S then a else b)) =
      vsum (charge G m)*b + sumL S (charge G m)*(a-b) := by
  have restrictS :
      sumL S (charge G m) = vsum (fun j => if j ∈ S then charge G m j else 0) := by
    have perm : ((List.finRange n).filter (fun j => decide (j ∈ S))).Perm S := by
      apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (List.nodup_finRange n)) hS).mpr
      simp
    have pe : (((List.finRange n).filter (fun j => decide (j ∈ S))).map (charge G m)).sum =
        (S.map (charge G m)).sum := (perm.map (charge G m)).foldr_eq' (fun x _ y _ z => Rat.add_left_comm y x z) 0
    change sumL _ _ = sumL _ _ at pe
    rw [← pe, sumL_filter]; simp [vsum]
  rw [restrictS]; unfold vsum
  rw [Rat.mul_comm _ b, Rat.mul_comm _ (a-b), ← sumL_mul, ← sumL_mul, ← sumL_add]
  apply sumL_congr; intro j _
  by_cases hj : j ∈ S <;> simp [hj] <;> grind only

private theorem combine_lower (C A k B a b : Rat) (hC : k+B ≤ C) (hA : k ≤ A)
    (hb : 0 ≤ b) (hab : b ≤ a) : k*a+B*b ≤ C*b+A*(a-b) := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hC hb
  have h₂ := Rat.mul_le_mul_of_nonneg_right hA (show 0 ≤ a-b by grind)
  grind

/-- Equation (6) bounds every individual path polynomial at the all-ones vector. -/
theorem value_at_one (G : SimpleGraph n) (d : Nat) (hd : 4 ≤ d) (reg : ∀ v, degree G v = d)
    (k : Nat) (hk : k ≤ 24) (m S : List (Fin n)) (h : Counts G d m S)
    (htotal : m.length + k = 28) (hs : S.length < m.length) :
    Moment.T d k S.length ≤ Q G d (fun _ => 1) k m := by
  induction k generalizing m S with
  | zero => exact Rat.le_refl
  | succ k ih =>
    let K := m.length
    let s := S.length
    let a := Moment.T d k s
    let b := Moment.T d k (s+1)
    have hk' : k ≤ 24 := by omega
    obtain ⟨_, hab⟩ := Moment.positive_monotone (by omega : 0 < d) hk' s
    have hb := (Moment.positive_monotone (by omega : 0 < d) hk' (s+1)).1
    have child := sumL_le (List.finRange n) (f := fun j => charge G m j*(if j ∈ S then a else b))
      (g := fun j => charge G m j*Q G d (fun _ => 1) k (j::m)) (fun j _ => by
        by_cases hj : 0 < coeff G m j
        · have e := extend G d reg h j hj
          by_cases ins : j ∈ S
          · rw [ite_eq_left ins] at e ⊢
            exact Rat.mul_le_mul_of_nonneg_left (ih hk' _ _ e (by simp; omega) (by simp; omega))
              Rat.natCast_nonneg
          · rw [ite_eq_right ins] at e ⊢
            exact Rat.mul_le_mul_of_nonneg_left (ih hk' _ _ e (by simp; omega) (by simp; omega))
              Rat.natCast_nonneg
        · have z : coeff G m j = 0 := by omega
          simp [charge,z])
    change vsum _ ≤ vsum _ at child
    rw [split_sum _ _ _ h.nodup] at child
    have eqK : 27-k = K := by unfold K; omega
    have hK : 0 < K := by unfold K; omega
    have ds : 1 ≤ d-1 := by omega
    have dif : 1 ≤ K-s := by unfold K s; omega
    have outpos := Nat.mul_le_mul ds dif
    have Aeq : ((K-1 : Nat) : Rat) = (K : Rat)-1 := by
      have hh := Rat.natCast_add (K-1) 1
      rw [Nat.sub_add_cancel hK] at hh; grind
    have deq : ((d-1 : Nat) : Rat) = (d : Rat)-1 := by
      have hh := Rat.natCast_add (d-1) 1
      rw [Nat.sub_add_cancel (by omega)] at hh; grind
    have seq : ((K-s : Nat) : Rat) = (K : Rat)-s := by
      have hh := Rat.natCast_add (K-s) s
      rw [Nat.sub_add_cancel (by unfold K s; omega)] at hh; grind
    have Beq : (((d-1)*(K-s)-1 : Nat) : Rat) = ((d : Rat)-1)*(K-s)-1 := by
      have hh := Rat.natCast_add ((d-1)*(K-s)-1) 1
      rw [Nat.sub_add_cancel (by omega), Rat.natCast_mul] at hh; grind
    have hC := h.total
    have hA := h.inside
    have cubic := combine_lower (vsum (charge G m)) (sumL S (charge G m)) ((K : Rat)-1)
      (((d : Rat)-1)*(K-s)-1) a b (by unfold K s; grind) hA hb hab
    have pos := Rat.mul_pos (Rat.natCast_lt_natCast.mpr (by omega : 0 < d))
      (Rat.natCast_lt_natCast.mpr hK)
    have key : ((K-1 : Nat) : Rat)*a + (((d-1)*(K-s)-1 : Nat) : Rat)*b ≤
        vsum (fun j => charge G m j*Q G d (fun _ => 1) k (j::m)) :=
      Rat.le_trans (by rw [Aeq, Beq]; exact cubic) child
    simp only [Moment.T, Q, eqK, Rat.natCast_mul]
    apply Rat.le_of_mul_le_mul_right (c := (d : Rat)*K) _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    change 1 + ((K-1 : Nat) : Rat)*a + (((d-1)*(K-s)-1 : Nat) : Rat)*b ≤ _
    grind

end FractionalChromatic.Paths
