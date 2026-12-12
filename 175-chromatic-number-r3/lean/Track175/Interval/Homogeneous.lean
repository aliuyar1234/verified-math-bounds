module

public import Track175.Interval.PositiveDigit
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! The table describes homogeneous Bernstein polynomials. Multiplication
by the linear factor of each node gives a common polynomial times a
nonzero constant. The sum of the columns fixes their normalization. -/
noncomputable section
namespace Track175.Interval.Grid
open Finset
set_option maxHeartbeats 600000

def mon (d j : ℕ) (u : ℝ) := u^j*(1-u)^(d-j)
def basis (t : Table) (i : ℕ) (u : ℝ) :=
  ∑ j ∈ range 96, (at2 t j i:ℝ) * mon 95 j u
def common (t : Table) (u : ℝ) := ∑ j ∈ range 97, (target t j:ℝ)*mon 96 j u

theorem mono_step {j : ℕ} (hj : j < 96) (u : ℝ) :
    u * mon 95 j u = mon 96 (j+1) u ∧
    (1-u) * mon 95 j u = mon 96 j u := by
  unfold mon
  rw [show 96-(j+1) = 95-j by omega,show 96-j = 95-j+1 by omega,pow_succ,pow_succ]
  constructor <;> ring

theorem split_step (t : Table) (i : ℕ) (x u : ℝ) :
    (u-x)*basis t i u =
      (∑ j ∈ range 96, (1-x)*at2 t j i * mon 96 (j+1) u) -
      ∑ j ∈ range 96, x*at2 t j i * mon 96 j u := by
  rw [basis,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  obtain ⟨ha,hb⟩ := mono_step (mem_range.mp hj) u
  rw [← ha,← hb]
  ring

theorem basis_equation {t : Table} {a i : ℕ} (h : relation t a i) (u : ℝ) :
    factor t i ≠ 0 ∧ (u-loc a i)*basis t i u = factor t i * common t u := by
  simp only [relation,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hf,ha,hb⟩,hc⟩ := h
  refine ⟨hf,?_⟩
  let x := (loc a i:ℝ)
  let f := (factor t i:ℝ)
  have he (j : ℕ) (hj : j ∈ range 95) :
      (1-x)*at2 t j i * mon 96 (j+1) u - x*at2 t (j+1) i * mon 96 (j+1) u =
        f * ((target t (j+1):ℝ)*mon 96 (j+1) u) := by
    rw [← sub_mul,← mul_assoc f]
    congr 1
    unfold f x
    exact_mod_cast hc j (mem_range.mp hj)
  have h₀ : -x * at2 t 0 i = f * target t 0 := by unfold x f; exact_mod_cast ha
  have h₁ : (1-x) * at2 t 95 i = f * target t 96 := by unfold x f; exact_mod_cast hb
  rw [split_step,common,sum_range_succ (n := 96),sum_range_succ (n := 95),
    sum_range_succ' (n := 95) (f := fun j => x*at2 t j i*mon 96 j u),
    sum_range_succ' (n := 95) (f := fun j => (target t j:ℝ)*mon 96 j u)]
  have hs := sum_congr rfl he
  rw [sum_sub_distrib,← mul_sum] at hs
  change _ + ((1-x)*at2 t 95 i)*mon 96 96 u - (_ + x*at2 t 0 i*mon 96 0 u) =
    f * (_ + (target t 96:ℝ)*mon 96 96 u)
  rw [h₁,neg_mul] at *
  linarith only [hs,congrArg (· * mon 96 0 u) h₀]

theorem normalization (u : ℝ) :
    ∑ j ∈ range 96, (norm j:ℝ)*mon 95 j u = D := by
  have he := add_pow u (1-u) 95
  rw [add_sub_cancel,one_pow] at he
  have hh := congrArg (fun z : ℝ => z*(D:ℝ)) he
  simp only [one_mul,sum_mul] at hh
  refine Eq.trans ?_ hh.symm
  apply sum_congr rfl
  intro j _
  rw [norm,mon,Int.cast_mul,Int.cast_natCast]
  ring

structure Verified (t : Table) (a y : ℕ) : Prop where
  equations : ∀ i < 96, relation t a i
  rows : ∀ j < 96, rowOK t j
  minimum : ∀ j < 96, lower t y j

variable {t : Table} {a y : ℕ} (h : Verified t a y)
include h

theorem basis_sum (u : ℝ) : ∑ i ∈ range 96, basis t i u = D := by
  unfold basis
  rw [sum_comm,← normalization u]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul,← Int.cast_sum,(select_weight (h.rows _ (mem_range.mp hj))).1]

theorem basis_zero {i j : ℕ} (hi : i < 96) (hj : j < 96) (hne : i ≠ j) :
    basis t i (loc a j) = 0 := by
  obtain ⟨hf,he⟩ := basis_equation (h.equations j hj) (loc a j)
  rw [sub_self,zero_mul,eq_comm] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hf)
  have hh := (basis_equation (h.equations i hi) (loc a j)).2
  rw [hz,mul_zero] at hh
  apply (mul_eq_zero.mp hh).resolve_left
  apply sub_ne_zero.mpr
  have ht : loc a j ≠ loc a i := by unfold loc; omega
  exact_mod_cast ht

theorem basis_value {j : ℕ} (hj : j < 96) (f : ℕ → ℝ) :
    ∑ i ∈ range 96, basis t i (loc a j) * f i = D * f j := by
  have he := basis_sum h (loc a j)
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)
    (fun _ hi hn => basis_zero h (mem_range.mp hi) hj hn)] at he
  rw [sum_eq_single_of_mem j (mem_range.mpr hj) (by
    intro i hi hn
    rw [basis_zero h (mem_range.mp hi) hj hn,zero_mul]),he]

end Track175.Interval.Grid
