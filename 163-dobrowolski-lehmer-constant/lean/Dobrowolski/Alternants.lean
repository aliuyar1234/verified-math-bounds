import Dobrowolski.GramMerge
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum

namespace Dobrowolski.Alternants

open Finset Matrix Polynomial

variable {R : Type*} [Field R]

/-- Successive Newton coefficients. Division by each linear factor works
also when several of the interpolation nodes coincide. -/
noncomputable def newton : {n : ℕ} → (Fin n → R) → Fin n → R[X] →ₗ[R] R
  | 0, _, i => i.elim0
  | n+1, x, i => Fin.cases (leval (x 0)) (fun j =>
      (newton (fun k : Fin n => x k.succ) j).comp
        (divByMonicHom (X-C (x 0)))) i

noncomputable def schur {n : ℕ} (x : Fin n → R) (t : Fin n → ℕ) : R :=
  (Matrix.of fun i j => newton x i (X^(t j))).det

private def gap {n : ℕ} (t : Fin (n+1) → ℕ) (j : Fin n) :=
  t j.succ - t j.castSucc

private def child {n : ℕ} (t : Fin (n+1) → ℕ) (k : ∀ j, Fin (gap t j)) (j : Fin n) :=
  t j.castSucc + (k j).val

private def power {n : ℕ} (t : Fin (n+1) → ℕ) (k : ∀ j, Fin (gap t j)) :=
  t 0 + ∑ j, (gap t j - 1 - (k j).val)

/-- Subtracting a multiple of the previous column simultaneously from
each column after the first preserves the determinant. -/
private theorem adjacent_columns {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (c : Fin n → R) :
    (Matrix.of fun i j => Fin.cases (A i 0) (fun k => A i k.succ-c k*A i k.castSucc) j).det =
      A.det := by
  let T : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => Fin.cases
    (if i=0 then 1 else 0) (fun k => (if i=k.succ then 1 else 0) -
      (if i=k.castSucc then c k else 0)) j
  have he : (Matrix.of fun i j => Fin.cases (A i 0) (fun k => A i k.succ-c k*A i k.castSucc) j) =
      A*T := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [mul_apply,T,mul_ite]
    · simp [mul_apply,T,mul_sub,sum_sub_distrib,mul_ite,mul_comm]
  have htri : T.IsUpperTriangular := by
    intro i j h
    change j < i at h
    refine Fin.cases (motive := fun j => j < i → T i j = 0) ?_ (fun k hk => ?_) j h
    · intro hi
      simp [T,ne_of_gt hi]
    · simp [T,ne_of_gt hk,ne_of_gt (Fin.castSucc_lt_succ.trans hk)]
  rw [he,det_mul,det_of_isUpperTriangular htri]
  have hdiag (j : Fin (n+1)) : T j j = 1 := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [T]
    · simp [T,ne_of_gt (Fin.castSucc_lt_succ (i := k))]
  simp [hdiag]

private theorem column_expansion {n : ℕ} {ι : Fin n → Type*} [∀ j, Fintype (ι j)]
    (v : ∀ j, ι j → Fin n → R) (c : ∀ j, ι j → R) :
    (Matrix.of fun i j => ∑ k, c j k * v j k i).det =
      ∑ k : ∀ j, ι j, (∏ j, c j (k j))*(Matrix.of fun i j => v j (k j) i).det := by
  classical
  simp only [det_apply',of_apply,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [prod_mul_distrib]
  apply sum_congr rfl
  intro σ _
  ring

private theorem divide_gap (y : R) (a b : ℕ) (hab : a ≤ b) :
    (X^b - y^(b-a) • X^a : R[X]) /ₘ (X-C y) =
      ∑ k : Fin (b-a), y^(b-a-1-k.val) • X^(a+k.val) := by
  have h : (X-C y) * (∑ k : Fin (b-a), y^(b-a-1-k.val) • (X:R[X])^(a+k.val)) =
      X^b - y^(b-a) • X^a := by
    have e := geom_sum₂_mul (X:R[X]) (C y) (b-a)
    rw [← Fin.sum_univ_eq_sum_range] at e
    simp_rw [smul_eq_C_mul, pow_add, map_pow]
    calc _ = X^a*((∑ k : Fin (b-a), X^k.val * C y^(b-a-1-k.val))*(X-C y)) := by
               simp only [Finset.mul_sum,Finset.sum_mul]
               apply sum_congr rfl
               intro i _
               ring
         _ = _ := by rw [e,mul_sub,← pow_add,Nat.add_sub_of_le hab]; ring
  rw [← h,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

/-- Interlacing expansion of the normalized alternant. The coefficients
are counts and the identity holds at coincident nodes as well. -/
theorem branching {n : ℕ} (x : Fin (n+1) → R) (t : Fin (n+1) → ℕ) (ht : StrictMono t) :
    schur x t = ∑ k : ∀ j, Fin (gap t j),
      x 0 ^ (power t k) * schur (fun i : Fin n => x i.succ) (child t k) := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => newton x i (X^(t j))
  let y := x 0
  let B : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j =>
    Fin.cases (A i 0) (fun k => A i k.succ - y^gap t k*A i k.castSucc) j
  have hB : B.det = A.det := adjacent_columns A _
  have hzero (k : Fin n) : B 0 k.succ = 0 := by
    have hh := ht (Fin.castSucc_lt_succ (i := k))
    simp [B,A,newton,y,gap, ← pow_add,Nat.sub_add_cancel hh.le]
  have hb (i j : Fin n) : B i.succ j.succ =
      ∑ k : Fin (gap t j), y^(gap t j-1-k.val) *
        newton (fun q : Fin n => x q.succ) i (X^(t j.castSucc+k.val)) := by
    let l := newton (fun q : Fin n => x q.succ) i
    change l ((X^t j.succ) /ₘ (X-C y)) -
      y^gap t j*l ((X^t j.castSucc) /ₘ (X-C y)) = _
    rw [← smul_eq_mul,← map_smul l,← map_sub,← smul_divByMonic,← sub_divByMonic]
    unfold gap
    rw [divide_gap y (t j.castSucc) (t j.succ) (ht Fin.castSucc_lt_succ).le,map_sum]
    simp only [map_smul,smul_eq_mul,l]
  change A.det = _
  rw [← hB,det_succ_row_zero,Fin.sum_univ_succ]
  simp only [hzero,mul_zero,zero_mul,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,
    Fin.succAbove_zero]
  have hfirst : B 0 0 = y^t 0 := by simp [B,A,newton,y]
  rw [hfirst]
  have hmat : (B.submatrix Fin.succ Fin.succ) = Matrix.of (fun i j =>
      ∑ k : Fin (gap t j), y^(gap t j-1-k.val) *
        newton (fun q : Fin n => x q.succ) i (X^(t j.castSucc+k.val))) := by ext i j; exact hb i j
  rw [hmat,column_expansion,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [prod_pow_eq_pow_sum,← mul_assoc,← pow_add]
  rfl

private theorem child_strict {n : ℕ} (t : Fin (n+1) → ℕ) (ht : StrictMono t)
    (k : ∀ j, Fin (gap t j)) : StrictMono (child t k) := by
  intro i j hij
  have hstep := ht (Fin.castSucc_lt_succ (i := i))
  have hl := (k i).isLt
  have hle : i.succ ≤ j.castSucc := by exact hij
  have hm := ht.monotone hle
  unfold gap at hl
  unfold child
  omega

private theorem power_le {n B : ℕ} (t : Fin (n+1) → ℕ) (ht : StrictMono t)
    (hB : ∀ i, t i ≤ B+i.val) (k : ∀ j, Fin (gap t j)) : power t k ≤ B := by
  have hadd (j : Fin n) : gap t j + t j.castSucc = t j.succ :=
    Nat.sub_add_cancel (ht Fin.castSucc_lt_succ).le
  have hgap (j : Fin n) : gap t j - 1 + 1 = gap t j := by
    have := ht (Fin.castSucc_lt_succ (i := j))
    unfold gap
    omega
  have h₁ := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => hadd j)
  have h₂ := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => hgap j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h₁ h₂
  have h₃ : (∑ i, t i) = t 0 + ∑ j : Fin n, t j.succ := Fin.sum_univ_succ t
  have h₄ : (∑ i, t i) = (∑ j : Fin n, t j.castSucc) + t (Fin.last n) := Fin.sum_univ_castSucc t
  have htel : t 0 + ∑ j, gap t j = t (Fin.last n) := by
    apply Nat.add_right_cancel (m := ∑ j : Fin n, t j.castSucc)
    calc _ = t 0 + ∑ j : Fin n, t j.succ := by rw [← h₁,add_assoc]
         _ = _ := by rw [← h₃,h₄,add_comm]

  have h₅ := hB (Fin.last n)
  have h₆ := Finset.sum_le_sum (s := (univ : Finset (Fin n)))
    (fun j _ => Nat.sub_le (gap t j - 1) (k j).val)
  unfold power
  suffices hh : t 0 + (∑ j, (gap t j - 1 - (k j).val)) + n ≤ B+n by exact Nat.le_of_add_le_add_right hh
  calc t 0 + _ + n ≤ t 0 + (∑ j, (gap t j - 1)) + n := Nat.add_le_add_right (Nat.add_le_add_left h₆ _) _
       _ = t 0 + ∑ j, gap t j := by rw [add_assoc,h₂]
       _ = _ := htel
       _ ≤ B+n := h₅

/-- At one the normalized alternant is a nonnegative integer. Its value
controls arbitrary radii, with at most B powers per variable whenever
the largest selected monomial degree is at most B+n-1. -/
theorem schur_radius {n : ℕ} (x : Fin n → ℂ) (t : Fin n → ℕ) (ht : StrictMono t)
    {B : ℕ} (hB : ∀ i, t i ≤ B+i.val) :
    ∃ m : ℕ, schur (fun _ : Fin n => (1:ℂ)) t = m ∧
      ‖schur x t‖ ≤ (∏ i, max 1 ‖x i‖ ^ B) * m := by
  classical
  induction n with
  | zero => exact ⟨1,by simp [schur],by simp [schur]⟩
  | succ n ih =>
    have hc (k : ∀ j, Fin (gap t j)) (i : Fin n) : child t k i ≤ B+i.val := by
      have h := hB i.succ
      have hh := ht (Fin.castSucc_lt_succ (i := i))
      have hk := (k i).isLt
      simp only [Fin.val_succ] at h
      unfold child gap at *
      omega
    choose m hm hnorm using fun k => ih (fun i => x i.succ) (child t k) (child_strict t ht k) (hc k)
    refine ⟨∑ k, m k,?_,?_⟩
    · rw [branching _ t ht, Nat.cast_sum]
      simp only [one_pow,one_mul,hm]
    · rw [branching x t ht,Fin.prod_univ_succ,Nat.cast_sum,Finset.mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k _
      rw [norm_mul,norm_pow]
      have hpow := (pow_le_pow_left₀ (norm_nonneg (x 0)) (le_max_right 1 _) (power t k)).trans
        (pow_le_pow_right₀ (le_max_left 1 _) (power_le t ht hB k))
      exact (mul_le_mul hpow (hnorm k) (norm_nonneg _) (by positivity)).trans_eq (mul_assoc ..).symm

theorem schur_identity {n : ℕ} (x : Fin n → R) :
    schur x (fun j => j.val) = 1 := by
  induction n with
  | zero => simp [schur]
  | succ n ih =>
    let t : Fin (n+1) → ℕ := fun j => j.val
    have hg (j : Fin n) : gap t j = 1 := by simp [gap,t]
    have hk (k : ∀ j, Fin (gap t j)) (j : Fin n) : (k j).val = 0 := by
      have hh := (k j).isLt.trans_le (hg j).le
      omega
    have hchild (k : ∀ j, Fin (gap t j)) : child t k = fun i => i.val := by
      funext i
      simp [child,t,hk k]
    have hp (k : ∀ j, Fin (gap t j)) : power t k = 0 := by simp [power,hg,t]
    change schur x t = _
    rw [branching x t (fun _ _ h => h)]
    simp only [hp,pow_zero,one_mul,hchild,ih,sum_const,card_univ,
      Fintype.card_pi,Fintype.card_fin,hg,prod_const_one,one_smul]

end Dobrowolski.Alternants
