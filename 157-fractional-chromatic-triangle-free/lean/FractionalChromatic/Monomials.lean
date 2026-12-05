import FractionalChromatic.Compensation
import FractionalChromatic.TwoHop

namespace FractionalChromatic.Paths
open TwoHop

def M (a : Fin n → Rat) : List (Fin n) → Rat
  | [] => 1
  | i::m => a i*M a m

def mDrift (G : SimpleGraph n) (d : Nat) (a : Fin n → Rat) (m : List (Fin n)) :=
  M a m * (sumL m (neighbors G a) - (d : Rat)*m.length)

theorem M_nonneg (a : Fin n → Rat) (ha : ∀ i, 0 ≤ a i) (m : List (Fin n)) :
    0 ≤ M a m := by
  induction m with
  | nil => change (0 : Rat) ≤ 1; decide +kernel
  | cons i m ih => exact Rat.mul_nonneg (ha i) ih

theorem M_mono {a b : Fin n → Rat} (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i)
    (m : List (Fin n)) : M a m ≤ M b m := by
  induction m with
  | nil => exact Rat.le_refl
  | cons i m ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_right (h i) (M_nonneg a ha m)
    have h₂ := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_trans (ha i) (h i))
    exact Rat.le_trans h₁ h₂

theorem M_one (m : List (Fin n)) : M (fun _ => 1) m = 1 := by
  induction m <;> simp [M, *]

private theorem incidence_sum (G : SimpleGraph n) (a : Fin n → Rat) (m : List (Fin n)) :
    sumL m (neighbors G a) = vsum (fun j => (inc G m j : Rat)*a j) := by
  unfold neighbors vsum
  rw [sumL_swap]
  apply sumL_congr; intro j _
  unfold inc
  rw [← sumL_count, Rat.mul_comm, ← sumL_mul]
  apply sumL_congr; intro i _
  rw [G.symm j i]; cases G.adj i j <;> simp

private theorem deleted (G : SimpleGraph n) (a : Fin n → Rat) (z : Fin n) (m : List (Fin n)) :
    M (eraseClosed G a z) m = if m.any (closed G z) then 0 else M a m := by
  induction m with
  | nil => rfl
  | cons i m ih =>
    simp only [M, List.any_cons, eraseClosed, ih]
    by_cases h : closed G z i = true <;> by_cases q : m.any (closed G z) = true <;> simp [h,q]

private theorem hit_iff (G : SimpleGraph n) {m S : List (Fin n)} (h : Counts G d m S)
    (z : Fin n) : m.any (closed G z) = true ↔ 0 < inc G m z := by
  rw [List.any_eq_true]
  change _ ↔ 0 < m.countP (G.adj z)
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨i, hi, hit⟩
    simp only [closed, Bool.or_eq_true, beq_iff_eq] at hit
    rcases hit with rfl | edge
    · obtain ⟨u, hu, eu⟩ := h.linked z ((h.same z).mpr hi)
      exact ⟨u, (h.same u).mp hu, eu⟩
    · exact ⟨i, hi, edge⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i,hi,by simp [closed,e]⟩

/-- The actual directional monomial and its actual closed-neighborhood deletions. -/
theorem monomial_rule (G : SimpleGraph n) (d : Nat) {m S : List (Fin n)}
    (h : Counts G d m S) (a : Fin n → Rat) :
    mDrift G d a m + vsum (fun z => a z*(M (eraseClosed G a z) m - M a m)) =
      -((d : Rat)*m.length)*M a m + vsum (fun z => charge G m z*M a (z::m)) := by
  unfold mDrift
  rw [incidence_sum]
  have sumEq : M a m * vsum (fun z => (inc G m z : Rat)*a z) +
      vsum (fun z => a z*(M (eraseClosed G a z) m-M a m)) =
      vsum (fun z => charge G m z*M a (z::m)) := by
    unfold vsum
    rw [← sumL_mul, ← sumL_add]
    apply sumL_congr; intro z _
    rw [deleted]; unfold charge coeff
    by_cases hz : 0 < inc G m z
    · have eqn := Rat.natCast_add (inc G m z-1) 1
      rw [Nat.sub_add_cancel hz] at eqn
      rw [ite_eq_left ((hit_iff G h z).mpr hz), M]
      grind only
    · have none : m.any (closed G z) ≠ true := fun e => hz ((hit_iff G h z).mp e)
      have e : inc G m z = 0 := by omega
      simp only [ite_eq_right none, e, Nat.zero_sub, M]
      grind only
  grind only

theorem Q_mono (G : SimpleGraph n) (d : Nat) (hd : 0 < d) {F H : List (Fin n) → Rat}
    (h : ∀ m, F m ≤ H m) (k : Nat) (m : List (Fin n)) (hm : 0 < m.length) :
    Q G d F k m ≤ Q G d H k m := by
  induction k generalizing m with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have hs := sumL_le (List.finRange n) (fun j _ =>
      Rat.mul_le_mul_of_nonneg_left (ih (j::m) (by simp)) (show 0 ≤ charge G m j from Rat.natCast_nonneg))
    have den := Rat.mul_pos (Rat.natCast_lt_natCast.mpr hd) (Rat.natCast_lt_natCast.mpr hm)
    unfold Q
    apply Rat.le_of_mul_le_mul_right (c := (d : Rat)*m.length) _ den
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den), Rat.div_mul_cancel (Rat.ne_of_gt den)]
    change vsum _ ≤ vsum _ at hs
    have := h m; grind

theorem Q_sum (G : SimpleGraph n) (d : Nat) (k : Nat) (m : List (Fin n))
    (l : List α) (F : α → List (Fin n) → Rat) :
    Q G d (fun m => sumL l (fun i => F i m)) k m = sumL l (fun i => Q G d (F i) k m) := by
  induction l with
  | nil =>
    have e := Q_linear G d (fun _ => 0) (fun _ => 0) 0 0 k m
    simpa [Rat.add_zero] using e
  | cons i l ih =>
    simp only [sumL_cons]
    have e := Q_linear G d (F i) (fun m => sumL l (fun j => F j m)) 1 1 k m
    simpa only [Rat.one_mul, ih] using e

private theorem Q_on_paths (G : SimpleGraph n) (d : Nat) (reg : ∀ v, degree G v = d)
    {F H : List (Fin n) → Rat} (e : ∀ m S, Counts G d m S → F m = H m)
    (k : Nat) (m S : List (Fin n)) (hc : Counts G d m S) :
    Q G d F k m = Q G d H k m := by
  induction k generalizing m S with
  | zero => rfl
  | succ k ih =>
    simp only [Q, e m S hc]
    congr 2
    apply sumL_congr; intro j _
    by_cases hj : 0 < coeff G m j
    · rw [ih _ _ (extend G d reg hc j hj)]
    · have hz : coeff G m j = 0 := by omega
      simp [charge, hz]

theorem Q_drift_bound (G : SimpleGraph n) (d : Nat) (hd : 0 < d) (reg : ∀ v, degree G v = d)
    (a : Fin n → Rat) (ha : ∀ i, 0 ≤ a i) (k : Nat) (m S : List (Fin n))
    (hc : Counts G d m S) (hm : 0 < m.length) :
    -M a m ≤ Q G d (mDrift G d a) k m + vsum (fun z => a z*
      (Q G d (M (eraseClosed G a z)) k m - Q G d (M a) k m)) := by
  let L m := -((d : Rat)*m.length)*M a m + vsum (fun j => charge G m j*M a (j::m))
  let J z m := a z*(M (eraseClosed G a z) m-M a m)
  have pay := discharge G d hd (M a) L (M_nonneg a ha) (fun _ => rfl) k m hm
  have eqn := Q_on_paths G d reg (F := fun m => mDrift G d a m + vsum (fun z => J z m))
    (H := L) (fun m S hs => monomial_rule G d hs a) k m S hc
  rw [← eqn] at pay
  have lin := Q_linear G d (mDrift G d a) (fun m => vsum (fun z => J z m)) 1 1 k m
  simp only [Rat.one_mul] at lin
  rw [lin] at pay
  unfold vsum at pay
  rw [Q_sum G d k m (List.finRange n) J] at pay
  have js (z : Fin n) : Q G d (J z) k m =
      a z*(Q G d (M (eraseClosed G a z)) k m - Q G d (M a) k m) := by
    have ev := Q_linear G d (M (eraseClosed G a z)) (M a) (a z) (-a z) k m
    have funEq : J z = (fun l => a z*M (eraseClosed G a z) l + -a z*M a l) := by
      funext l; unfold J; grind only
    rw [funEq, ev]; grind only
  simpa only [js, vsum] using pay

end FractionalChromatic.Paths
