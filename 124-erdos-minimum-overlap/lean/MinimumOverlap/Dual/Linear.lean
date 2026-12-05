import MinimumOverlap.PackingProof
import Mathlib.Algebra.BigOperators.Intervals

namespace MinimumOverlap.Certificate.Dual

/-- Integer coefficients with their lag indices. Repeated indices add. -/
abbrev Terms := List (ℕ × ℤ)

namespace Terms

def eval {R : Type*} [Ring R] (s : Terms) (x : ℕ → R) : R :=
  (s.map (fun p => (p.2:R)*x p.1)).sum

def coeff (s : Terms) (j : ℕ) : ℤ := (s.map (fun p => if p.1 = j then p.2 else 0)).sum

def budget (s : Terms) : ℕ := (s.map (fun p => p.2.natAbs)).sum

def fits (s : Terms) (n : ℕ) := ∀ p ∈ s, p.1 < n

theorem eval_coeff {R : Type*} [Ring R] (s : Terms) (n : ℕ) (h : fits s n) (x : ℕ → R) :
    eval s x = ∑ j : Fin n, ((coeff s j : ℤ):R)*x j := by
  induction s with
  | nil => simp [eval,coeff]
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have H := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [eval,coeff,List.map_cons,List.sum_cons,Int.cast_add,add_mul,Finset.sum_add_distrib] at H ⊢
    rw [H]
    congr 1
    let k : Fin n := ⟨p.1,hp⟩
    have hf (j : Fin n) : (((if p.1 = (j:ℕ) then p.2 else 0 : ℤ):ℤ):R)*x j =
        if k = j then (p.2:R)*x k else 0 := by
      by_cases hj : k = j
      · subst j; simp [k]
      · have hn : p.1 ≠ (j:ℕ) := fun he => hj (Fin.ext he)
        simp [hj,hn]
    simp_rw [hf]; simp [k]

private theorem abs_coeff (s : Terms) (j : ℕ) : (coeff s j).natAbs ≤ budget s := by
  induction s with
  | nil => simp [coeff,budget]
  | cons p ps ih =>
    simp only [coeff,budget,List.map_cons,List.sum_cons] at ih ⊢
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (by split <;> simp) ih)

private theorem place_succ (j : ℕ) : Packed.place (j+1) = Packed.radix*Packed.place j := by
  simp [Packed.place,Packed.radix,Nat.shiftLeft_eq,Nat.mul_add,pow_add,Nat.mul_comm]

theorem code_places (n : ℕ) (f : Fin n → ℤ) : Packed.code (List.ofFn f) =
    ∑ i : Fin n, f i * (Packed.place i : ℤ) := by
  induction n with
  | zero => simp [Packed.code]
  | succ n ih =>
    rw [List.ofFn_succ]
    change f 0 + (Packed.radix:ℤ)*Packed.code (List.ofFn (fun j => f j.succ)) = _
    rw [Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,Fin.val_succ,place_succ,Nat.cast_mul]
    have h0 : Packed.place 0 = 1 := rfl
    rw [h0]; push_cast; simp only [mul_one]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-- A signed radix calculation bounds the same linear expression evaluated at
any real lags in the unit box. -/
theorem packed_upper (s : Terms) (n : ℕ) (hs : fits s n) (hb : budget s < Packed.bias)
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    eval s x ≤ (Packed.positiveCoefficients n (eval s (fun j => (Packed.place j : ℤ))) : ℝ) := by
  let ds := List.ofFn (fun j : Fin n => coeff s j)
  have hn : ds.length = n := by simp [ds]
  have he : Packed.code ds = eval s (fun j => (Packed.place j : ℤ)) := by
    unfold ds
    rw [code_places,eval_coeff s n hs]
    simp
  rw [← he,← hn,Packed.positiveCoefficients_code ds (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (abs_coeff s i).trans_lt hb),eval_coeff s n hs]
  simp only [ds,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_sum,Int.cast_max,Int.cast_zero]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 0 ≤ (coeff s i:ℝ)
  · rw [max_eq_right h]; exact mul_le_of_le_one_right h (hx _).2
  · rw [max_eq_left (le_of_not_ge h)]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hx _).1

end Terms
end MinimumOverlap.Certificate.Dual
