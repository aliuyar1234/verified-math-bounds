import FractionalChromatic.TwoHop
import FractionalChromatic.GridRemainder

namespace FractionalChromatic
open TwoHop Kernel

def InCube (a : Fin n → Rat) := ∀ v, 0 ≤ a v ∧ a v ≤ 1

def demand (G : SimpleGraph n) (N : Nat) (a : Fin n → Rat) (v : Fin n) :=
  if a v = 0 then 0 else g N (neighbors G a v / a v)

def demandDrift (G : SimpleGraph n) (N : Nat) (a : Fin n → Rat) (v : Fin n) :=
  let b := neighbors G a
  let x := b v / a v
  if a v = 0 then 0 else gSlope N x * (neighbors G (fun y => a y*b y) v / a v - x*b v)

def pathSum (G : SimpleGraph n) (v : Fin n) (f : Fin n → Fin n → Rat) :=
  vsum fun z => if closed G v z then 0 else
    vsum fun y => if G.adj v y && G.adj z y then f y z else 0

theorem neighbor_nonneg (G : SimpleGraph n) (a : Fin n → Rat) (h : ∀ i, 0 ≤ a i) (v : Fin n) :
    0 ≤ neighbors G a v := by
  apply sumL_nonneg
  intro i _; split <;> first | exact h i | exact Rat.le_refl

theorem neighbor_cap (G : SimpleGraph n) {a : Fin n → Rat} (h : InCube a) (v : Fin n) :
    neighbors G a v ≤ (degree G v : Rat) := by
  unfold degree
  rw [← sumL_count]
  apply sumL_le
  intro i _; cases G.adj v i <;> simp <;> exact (h i).2

theorem neighbor_minus_one (G : SimpleGraph n) {a : Fin n → Rat} (h : InCube a)
    {v y : Fin n} (e : G.adj v y = true) : neighbors G a v - a y ≤ (degree G v : Rat)-1 := by
  have cmp : neighbors G a v + (1-a y) ≤ (degree G v : Rat) := by
    have single := vsum_single y (fun i => 1-a i)
    have count := sumL_count (List.finRange n) (G.adj v)
    unfold degree
    rw [← single, ← count]
    unfold neighbors vsum
    rw [← sumL_add]; apply sumL_le
    intro i _
    by_cases eq : i = y
    · subst i; simp [e]; grind
    · cases G.adj v i <;> simp [eq, Rat.add_zero] <;> exact (h i).2
  grind

theorem neighbor_ge (G : SimpleGraph n) {a : Fin n → Rat} (h : InCube a)
    {v y : Fin n} (e : G.adj v y = true) : a y ≤ neighbors G a v := by
  rw [← vsum_single y a]
  apply sumL_le
  intro i _
  by_cases eq : i = y
  · subst i; simp [e]
  · cases G.adj v i <;> simp [eq] <;> exact (h i).1

private theorem D_zero (N : Nat) (x : Rat) : D N x 0 = 0 := by unfold D; simp; grind

theorem D_many {N : Nat} (hN : 0 < N) (x : Rat) (l : List α) (f : α → Rat)
    (pos : ∀ i ∈ l, 0 ≤ f i) (cap : sumL l f ≤ x) :
    sumL l (fun i => D N x (f i)) ≤ D N x (sumL l f) := by
  induction l with
  | nil => simp [D_zero]
  | cons i l ih =>
    have p := pos i (by simp)
    have q j (hj : j ∈ l) := pos j (by simp [hj])
    have rest := sumL_nonneg l q
    simp only [sumL_cons] at cap ⊢
    have ind := ih q (by grind)
    have sup := D_superadd hN p rest cap
    grind

theorem common_le (G : SimpleGraph n) {a : Fin n → Rat} (h : InCube a) (v z : Fin n) :
    common G a v z ≤ neighbors G a v := by
  apply sumL_le
  intro y _; cases G.adj v y <;> cases G.adj z y <;> simp <;> exact (h y).1

/-- All two-edge paths ending at z together fit inside this single deletion remainder. -/
theorem pay_endpoint (G : SimpleGraph n) {N d : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) {a : Fin n → Rat} (cube : InCube a)
    {v : Fin n} (av : 0 < a v) (z : Fin n) :
    let x := neighbors G a v / a v
    (if closed G v z then 0 else
        vsum fun y => if G.adj v y && G.adj z y then a v*(a y)^2*D N d 1 else 0) ≤
      D N x (lost G a v z / a v) := by
  intro x
  cases hc : closed G v z
  case true => simp [lost, hc, Rat.div_def, D_zero]
  case false =>
    let f (y : Fin n) : Rat := if G.adj v y && G.adj z y then a y / a v else 0
    have nz := Rat.ne_of_gt av
    have eqmass : vsum f = common G a v z / a v := by
      unfold common vsum f
      simp only [Rat.div_def]
      rw [Rat.mul_comm _ (a v)⁻¹, ← sumL_mul]
      apply sumL_congr; intro y _
      cases G.adj v y && G.adj z y <;> simp [Rat.mul_comm]
    have pos (i : Fin n) : 0 ≤ f i := by
      unfold f; split
      · apply Rat.le_of_mul_le_mul_right (c := a v) _ av
        rw [Rat.zero_mul, Rat.div_mul_cancel nz]; exact (cube _).1
      · exact Rat.le_refl
    have cap : vsum f ≤ x := by
      rw [eqmass]; unfold x
      apply Rat.le_of_mul_le_mul_right (c := a v) _ av
      rw [Rat.div_mul_cancel nz, Rat.div_mul_cancel nz]; exact common_le _ cube _ _
    have total := D_many hN x (List.finRange n) f (fun i _ => pos i) cap
    change vsum _ ≤ D N x (vsum f) at total
    simp only [Bool.false_eq_true, ite_false, lost, hc]
    rw [← eqmass]
    apply Rat.le_trans _ total
    apply sumL_le
    intro y _
    cases e : G.adj v y && G.adj z y
    · simp only [f, e, Bool.false_eq_true, ite_false, D_zero]; exact Rat.le_refl
    · have vy := (Bool.and_eq_true_iff.mp e).1
      simp only [ite_true, f, e]
      exact D_path hN av (cube _).2 (cube _).1 (neighbor_ge G cube vy)
        (reg v ▸ neighbor_cap G cube v) (reg v ▸ neighbor_minus_one G cube vy)
        (Rat.natCast_le_natCast.mpr hd)

end FractionalChromatic
