import AmbidextrousSofa.BranchReplay
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace AmbidextrousSofa.Radix

abbrev QTerms := List (Nat × ℚ)

noncomputable def qEval (x : Nat → ℝ) : QTerms → ℝ
  | [] => 0
  | (i,a)::as => (a:ℝ)*x i + qEval x as

noncomputable def intEval (x : Nat → ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (i,a)::as => (a:ℝ)*x i + intEval x as

/-- A zero floored coefficient is omitted. Its rounding allowance is retained. -/
def roundedTerms (scale : Nat) (ts : QTerms) : List (Nat × Int) :=
  ts.filterMap fun (i,a) => let k := ⌊(scale:ℚ)*a⌋; if k=0 then none else some (i,k)

def errorTerms (scale : Nat) : QTerms → Int
  | [] => 0
  | (_,a)::ts => (if (⌊(scale:ℚ)*a⌋ : ℚ) = (scale:ℚ)*a then 0 else 2)+errorTerms scale ts

private theorem floor_le_real (r : ℚ) : (⌊r⌋ : ℝ) ≤ (r:ℝ) := by exact_mod_cast Int.floor_le r
private theorem real_le_ceil (r : ℚ) : (r:ℝ) ≤ (⌈r⌉ : ℝ) := by exact_mod_cast Int.le_ceil r

theorem roundedTerms_bound (scale : Nat) (ts : QTerms) (signed : Bool) (x : Nat → ℝ)
    (lower : ∀ i, (if signed then (-2:ℝ) else 0) ≤ x i) :
    intEval x (roundedTerms scale ts) ≤ (scale:ℝ)*qEval x ts+
      (if signed then (errorTerms scale ts:ℝ) else 0) := by
  induction ts with
  | nil => cases signed <;> simp [roundedTerms,intEval,qEval,errorTerms]
  | cons head ts ih =>
    rcases head with ⟨i,a⟩
    let r := (scale:ℚ)*a
    let k := ⌊r⌋
    have H : intEval x (roundedTerms scale ((i,a)::ts)) =
        (k:ℝ)*x i+intEval x (roundedTerms scale ts) := by
      by_cases h : ⌊(scale:ℚ)*a⌋=0
      · simp only [roundedTerms,List.filterMap_cons,k,r,h,ite_true,Int.cast_zero,zero_mul,zero_add]
      · simp only [roundedTerms,List.filterMap_cons,k,r,ite_eq_right h,intEval]
    have hlo := floor_le_real r
    have hhi : (r:ℝ)<(k:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one r
    have hr : (r:ℝ)=(scale:ℝ)*(a:ℝ) := by simp [r]
    rw [H]
    cases signed with
    | false =>
      simp only [Bool.false_eq_true,ite_false,add_zero] at lower ih ⊢
      have hh := mul_le_mul_of_nonneg_right hlo (lower i)
      change (k:ℝ)*x i+_ ≤ (scale:ℝ)*((a:ℝ)*x i+_)
      rw [hr] at hh
      linarith only [hh,ih]
    | true =>
      simp only [ite_true] at lower ih ⊢
      change (k:ℝ)*x i+_ ≤ (scale:ℝ)*((a:ℝ)*x i+_)+
        (((if (k:ℚ)=r then 0 else 2)+errorTerms scale ts : ℤ):ℝ)
      split_ifs with h
      · have hk : (k:ℝ)=(r:ℝ) := by exact_mod_cast h
        rw [hk,hr]
        push_cast
        linarith only [ih]
      · have hh := mul_nonneg (sub_nonneg.mpr hlo) (by linarith [lower i] : 0 ≤ x i+2)
        rw [hr] at hh hhi
        push_cast
        linarith only [hh,hhi,ih]

theorem termValue_scaled {n : Nat} (ts : List (Nat × Int)) (x : Nat → ℝ) (g : Nat)
    (indices : ∀ t ∈ ts, t.1<n) :
    termValue (fun i : Fin n => (g:ℝ)*x i.val) ts=(g:ℝ)*intEval x ts := by
  induction ts with
  | nil => simp [termValue,intEval]
  | cons head ts ih =>
    rcases head with ⟨i,a⟩
    have hx : i<n := indices (i,a) (by simp)
    simp only [termValue,intEval,dite_eq_left hx,ih (fun t ht => indices t (List.mem_cons_of_mem _ ht))]
    ring

theorem rounded_index {scale n : Nat} (ts : QTerms) (h : ∀ t ∈ ts,t.1<n) :
    ∀ t ∈ roundedTerms scale ts,t.1<n := by
  intro t ht
  obtain ⟨⟨j,a⟩,hj,he⟩ := List.mem_filterMap.mp ht
  dsimp only at he
  split at he
  · contradiction
  · obtain rfl := Option.some.inj he
    exact h _ hj

def roundedRhs (scale : Nat) (ts : QTerms) (b : ℚ) (signed : Bool) : Int :=
  ⌈(scale:ℚ)*b⌉+(if signed then errorTerms scale ts else 0)

def roundedRow (grid scale : Nat) (signed : Bool) (ts : QTerms) (b : ℚ) : Row :=
  sparseRow ((grid:ℤ)*roundedRhs scale ts b signed) (roundedTerms scale ts)

theorem roundedRow_holds {n : Nat} (grid scale : Nat) (signed : Bool) (ts : QTerms) (b : ℚ)
    (x : Nat → ℝ) (lower : ∀ i, (if signed then (-2:ℝ) else 0) ≤ x i) (indices : ∀ t ∈ ts,t.1<n)
    (hrow : qEval x ts ≤ (b:ℝ)) :
    (roundedRow grid scale signed ts b).holds (fun i : Fin n => (grid:ℝ)*x i.val) := by
  have hh := roundedTerms_bound scale ts signed x lower
  have hb := real_le_ceil ((scale:ℚ)*b)
  push_cast at hb
  have hsum : intEval x (roundedTerms scale ts) ≤ (roundedRhs scale ts b signed:ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg scale)).trans hb
    cases signed <;> simp [roundedRhs] at hh ⊢ <;> linarith only [hh,h]
  apply valid_sparseRow _ _ _ (rounded_index ts indices)
  rw [termValue_scaled _ _ _ (rounded_index ts indices)]
  push_cast
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg grid)

end AmbidextrousSofa.Radix
