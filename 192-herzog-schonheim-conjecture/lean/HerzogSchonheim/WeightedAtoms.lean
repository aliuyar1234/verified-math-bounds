module

public import HerzogSchonheim.Geometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact atom weights and strictness for a finite set of distinct indices -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical
variable {r : ℚ} {j k : ℕ} {c : Box}

noncomputable def flag (p : Prop) : ℚ := if p then 1 else 0
@[simp] theorem flag_true (p : Prop) (h : p) : flag p = 1 := by simp [flag,h]
@[simp] theorem flag_false (p : Prop) (h : ¬p) : flag p = 0 := by simp [flag,h]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_true _ hp,flag_true _ (h hp)]
  rw [flag_false _ hp];unfold flag;split <;> simp

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> simp [flag,hp]

theorem geo_exact (h : j < k) : geometric r k (fun i => flag (i = j)) = (1-r)*r^j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      simp only [geometric,flag_true _ True.intro,Nat.succ_ne_zero,flag_false _ not_false,
        geo_const,pow_zero]
      ring
    | succ j =>
      simp only [geometric, Nat.succ.injEq,flag_false _ (Nat.zero_ne_add_one _),ih (by omega : j < k)]
      ring

theorem geo_cap (r : ℚ) (k : ℕ) :
    geometric r k (fun i => flag (i = k)) = r^k := by
  induction k with
  | zero => simp [geometric,flag]
  | succ k ih =>
    simp only [geometric,Nat.succ.injEq,flag_false _ (Nat.zero_ne_add_one _),ih]
    ring

theorem atom_step (a : Axis) (c : Box) (b : ℕ) (u : Point) :
    avg (a::c) (fun x => flag (x = b::u)) =
      avg c (fun y => flag (y = u)) * geometric a.r a.cap (fun i => flag (i = b)) := by
  rw [avg]
  simp only [List.cons.injEq,and_comm (a := _ = b),flag_and]
  simp_rw [mul_comm (flag (_ = u)),avg_scale,mul_comm (flag (_ = b))]
  exact geo_scale _ _

theorem avg_atom {d : ℕ} (h : Fits c d) :
    avg c (fun x => flag (x = code c d)) = base c * wt c d := by
  induction c with
  | nil => simp [avg,code,flag,base,wt]
  | cons a c ih =>
    have hd : Fits c d := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [show code (a::c) d = a.level d :: code c d from rfl, atom_step,ih hd,
      geo_exact (h a List.mem_cons_self)]
    simp only [base,wt,List.map_cons,List.prod_cons]
    ring

theorem avg_high (c : Box) : 0 < avg c (fun x => flag (x = highPoint c)) := by
  induction c with
  | nil => simp [avg,highPoint,flag]
  | cons a c ih =>
    rw [show highPoint (a::c) = a.cap :: highPoint c from rfl,atom_step,geo_cap]
    exact mul_pos ih (pow_pos a.pos _)

theorem code_pass {d : ℕ} (c : Box) : Pass c d (code c d) := by
  induction c with
  | nil => trivial
  | cons a c ih => exact ⟨le_rfl,ih⟩

theorem Fits.high {d : ℕ} (h : Fits c d) : Pass c d (highPoint c) := by
  induction c with
  | nil => trivial
  | cons a c ih =>
    exact ⟨(h a List.mem_cons_self).le, ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem wt_congr {d e : ℕ} (h : code c d = code c e) : wt c d = wt c e := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨he,hc⟩ := List.cons.inj h
    exact congrArg₂ (· * ·) (congrArg (fun i : ℕ => a.r ^ i) he) (ih hc)

noncomputable def density {ι : Type*} (c : Box) (S : Finset ι) (d : ι → ℕ) : ℚ :=
  avg c fun x => flag (∃ i ∈ S, Pass c (d i) x)

theorem strict_lower {ι : Type*} {S : Finset ι} {d : ι → ℕ} (hne : c ≠ []) (hs : S.Nonempty)
    (hi : Set.InjOn d S) (hf : ∀ i ∈ S, Fits c (d i)) (hw : ∀ i ∈ S, wt c (d i) = (d i:ℚ)⁻¹) :
    base c * (∑ i ∈ S, (d i:ℚ)⁻¹) < density c S d := by
  have he (x : Point) : (∑ i ∈ S, flag (x = code c (d i))) + flag (x = highPoint c)
      ≤ flag (∃ i ∈ S, Pass c (d i) x) := by
    by_cases h : ∃ i ∈ S, x = code c (d i)
    · obtain ⟨i,hi',rfl⟩ := h
      rw [sum_eq_single_of_mem i hi', flag_true _ rfl, flag_true (∃ j ∈ S, Pass c (d j) (code c (d i))) ⟨i,hi',code_pass _⟩]
      · have hh : code c (d i) ≠ highPoint c := by
          intro hx
          cases c with
          | nil => contradiction
          | cons a c => exact (hf i hi' a List.mem_cons_self).ne (List.cons.inj hx).1
        rw [flag_false _ hh,add_zero]
      intro j hj hji
      apply flag_false
      intro hx
      have hh := wt_congr hx
      rw [hw i hi',hw j hj,inv_inj,Nat.cast_inj] at hh
      exact hji (hi hj hi' hh.symm)
    push Not at h
    rw [sum_eq_zero (fun i hi => flag_false _ (h i hi)),zero_add]
    obtain ⟨i,hi⟩ := hs
    exact flag_mono fun hu => ⟨i,hi,hu.symm ▸ (hf i hi).high⟩
  have hh := avg_mono (c := c) he
  rw [avg_add,avg_sum c S (fun i x => flag (x = code c (d i)))] at hh
  have hsum : ∑ i ∈ S, avg c (fun x => flag (x = code c (d i))) =
      base c * ∑ i ∈ S, (d i:ℚ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun i h => by rw [avg_atom (hf i h),hw i h]
  rw [hsum] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (avg_high c)) hh

end HerzogSchonheim.Exponents
