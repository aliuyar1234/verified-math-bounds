import Dobrowolski.Confluent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

namespace Dobrowolski

open Finset Matrix

/-- Cauchy–Binet with all ordered tuples of rows. Repeated rows give zero,
and every unordered set of the correct size occurs once per permutation. -/
theorem cauchyBinet_ordered {R : Type*} [CommRing R] {a N : ℕ}
    (A : Matrix (Fin a) (Fin N) R) (B : Matrix (Fin N) (Fin a) R) :
    ∑ f : Fin a → Fin N, (A.submatrix id f).det * (B.submatrix f id).det =
      (Fintype.card (Equiv.Perm (Fin a)):R) * (A*B).det := by
  classical
  let w (f : Fin a → Fin N) := (A.submatrix id f).det * ∏ i, B (f i) i
  have hex : (A*B).det = ∑ f, w f := by
    simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    simp only [w, det_apply', submatrix_apply, id_eq, Finset.sum_mul, prod_mul_distrib]
    apply sum_congr rfl
    intro σ _
    ring
  calc _ = ∑ σ : Equiv.Perm (Fin a), ∑ f : Fin a → Fin N, w (f ∘ σ) := by
         rw [sum_comm]
         apply sum_congr rfl
         intro f _
         conv_lhs => arg 2; rw [Matrix.det_apply']
         rw [mul_sum]
         apply sum_congr rfl
         intro σ _
         have hd := Matrix.det_permute' σ (A.submatrix id f)
         change (A.submatrix id (f ∘ σ)).det = _ at hd
         simp only [w, hd, submatrix_apply, Function.comp_apply, id_eq]
         ring
       _ = ∑ _ : Equiv.Perm (Fin a), (A*B).det := by
         apply sum_congr rfl
         intro σ _
         rw [hex]
         exact (σ.symm.arrowCongr (Equiv.refl (Fin N))).sum_comp w
       _ = _ := by simp

noncomputable def blockMinor {a N : ℕ} (u : Fin a ↪o Fin N) (z : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin a =>
    (((u i).val.choose j.val : ℕ) : ℂ) * z^((u i).val-j.val)).det

private theorem index_le_selected {a N : ℕ} (u : Fin a ↪o Fin N) (i : Fin a) :
    i.val ≤ (u i).val := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ a =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := u.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      change (u i.castSucc).val < (u i.succ).val at h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem selected_le_index_add {a N : ℕ} (u : Fin a ↪o Fin N) (i : Fin a) :
    (u i).val ≤ i.val+(N-a) := by
  let v : Fin a ↪o Fin N := OrderEmbedding.ofStrictMono
    (fun j : Fin a => (u j.rev).rev) (fun _ _ h => Fin.rev_lt_rev.mpr (u.strictMono
      (Fin.rev_lt_rev.mpr h)))
  have h := index_le_selected v i.rev
  change i.rev.val ≤ (u i.rev.rev).rev.val at h
  rw [Fin.rev_rev] at h
  simp only [Fin.val_rev] at h
  have := i.isLt
  have := (u i).isLt
  omega

/-- Row and column scaling extracts the precise radial power of each minor. -/
theorem blockMinor_scale {a N : ℕ} (u : Fin a ↪o Fin N) {z : ℂ} (hz : z ≠ 0) :
    blockMinor u z = z^((∑ i, (u i).val) - ∑ i : Fin a, i.val) * blockMinor u 1 := by
  let B (w : ℂ) : Matrix (Fin a) (Fin a) ℂ := Matrix.of fun i j =>
    (((u i).val.choose j.val : ℕ) : ℂ) * w^((u i).val-j.val)
  have he : (Matrix.of fun i j : Fin a => z^j.val * B z i j) =
      Matrix.of (fun i j => z^(u i).val * B 1 i j) := by
    ext i j
    simp only [B, of_apply, one_pow, mul_one]
    by_cases h : j.val ≤ (u i).val
    · rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h, mul_comm]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul_row, Matrix.det_mul_column, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum] at he'
  have hl : ∑ i : Fin a, i.val ≤ ∑ i, (u i).val :=
    sum_le_sum fun i _ => index_le_selected u i
  change (B z).det = _ * (B 1).det
  apply mul_left_cancel₀ (pow_ne_zero (∑ i : Fin a, i.val) hz)
  rw [he', ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

theorem blockMinor_radius_bound {a N : ℕ} (u : Fin a ↪o Fin N) {z : ℂ} (hz : z ≠ 0) :
    ‖blockMinor u z‖ ≤ max 1 ‖z‖ ^ (a*(N-a)) * ‖blockMinor u 1‖ := by
  have hs := sum_le_sum (s := (univ : Finset (Fin a))) fun i _ => selected_le_index_add u i
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have he : ((∑ i, (u i).val) - ∑ i : Fin a, i.val) ≤ a*(N-a) := by omega
  rw [blockMinor_scale u hz, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 _) _).trans
    (pow_le_pow_right₀ (le_max_left 1 _) he)

/-- The squared sum of the ordered row minors, the expression in the
Cauchy–Binet formula for a block, has the sharp radial exponent. -/
theorem block_squared_minors_bound {a N : ℕ} (rows : Finset (Fin a ↪o Fin N))
    {z : ℂ} (hz : z ≠ 0) :
    ∑ u ∈ rows, ‖blockMinor u z‖^2 ≤
      max 1 ‖z‖ ^ (2*a*(N-a)) * ∑ u ∈ rows, ‖blockMinor u 1‖^2 := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro u _
  have h := pow_le_pow_left₀ (norm_nonneg _) (blockMinor_radius_bound u hz) 2
  rwa [mul_pow, ← pow_mul, show a*(N-a)*2 = 2*a*(N-a) by ring] at h

/-- The rectangular block of divided derivatives, indexed by monomial
degree and derivative order. -/
noncomputable def derivativeBlock (N a : ℕ) (z : ℂ) : Matrix (Fin N) (Fin a) ℂ :=
  Matrix.of fun i j => (i.val.choose j.val : ℂ) * z^(i.val-j.val)

theorem sort_rows {a N : ℕ} (f : Fin a → Fin N) (hf : Function.Injective f) :
    ∃ (u : Fin a ↪o Fin N) (σ : Equiv.Perm (Fin a)), ∀ i, f i = u (σ i) := by
  classical
  let s := univ.image f
  have hc : s.card = a := by simp [s, Finset.card_image_of_injective _ hf]
  let g (i : Fin a) : s := ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j he => hf (congrArg Subtype.val he), ?_⟩
    intro j
    obtain ⟨i,_,hi⟩ := mem_image.mp j.2
    exact ⟨i,Subtype.ext hi⟩
  let e := s.orderIsoOfFin hc
  refine ⟨s.orderEmbOfFin hc,(Equiv.ofBijective g hg).trans e.symm.toEquiv,?_⟩
  intro i
  exact congrArg Subtype.val (e.apply_symm_apply (g i)).symm

theorem minor_norm_permute {a : ℕ} (B : Matrix (Fin a) (Fin a) ℂ)
    (σ : Equiv.Perm (Fin a)) : ‖(B.submatrix σ id).det‖ = ‖B.det‖ := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem tuple_minor_bound {a N : ℕ} (f : Fin a → Fin N) {z : ℂ} (hz : z ≠ 0) :
    ‖((derivativeBlock N a z).submatrix f id).det‖ ≤ max 1 ‖z‖^(a*(N-a)) *
      ‖((derivativeBlock N a 1).submatrix f id).det‖ := by
  classical
  by_cases hf : Function.Injective f
  · obtain ⟨u,σ,hu⟩ := sort_rows f hf
    have hm (w : ℂ) : ‖((derivativeBlock N a w).submatrix f id).det‖ = ‖blockMinor u w‖ := by
      have he : (derivativeBlock N a w).submatrix f id =
          ((derivativeBlock N a w).submatrix u id).submatrix σ id := by
        ext i j
        simp only [submatrix_apply, id_eq, hu i]
      rw [he, minor_norm_permute]
      rfl
    rw [hm,hm]
    exact blockMinor_radius_bound u hz
  · obtain ⟨i,j,hij,hn⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa only [Function.Injective, not_forall, exists_prop] using hf
    have hd (w : ℂ) : ((derivativeBlock N a w).submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hn (funext fun k => by simp [hij])
    simp [hd]

/-- Squared Gram volume as the sum of squared ordered minors divided by
the number of permutations. -/
theorem gram_ordered_minors {a N : ℕ} (B : Matrix (Fin N) (Fin a) ℂ) :
    ∑ f : Fin a → Fin N, ‖(B.submatrix f id).det‖^2 =
      (Fintype.card (Equiv.Perm (Fin a)):ℝ) * (B.conjTranspose * B).det.re := by
  classical
  have h := cauchyBinet_ordered B.conjTranspose B
  have he (f : Fin a → Fin N) :
      (B.conjTranspose.submatrix id f).det * (B.submatrix f id).det =
        ((‖(B.submatrix f id).det‖^2 : ℝ):ℂ) := by
    rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
    rfl
  simp_rw [he] at h
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using hr

/-- The actual squared block volume satisfies the radial Gram bound. -/
theorem gram_block_radius_bound (N a : ℕ) {z : ℂ} (hz : z ≠ 0) :
    let B := derivativeBlock N a
    ((B z).conjTranspose * B z).det.re ≤
      max 1 ‖z‖^(2*a*(N-a)) * ((B 1).conjTranspose * B 1).det.re := by
  dsimp only
  let B := derivativeBlock N a
  have h (f : Fin a → Fin N) := pow_le_pow_left₀ (norm_nonneg _) (tuple_minor_bound f hz) 2
  simp only [mul_pow, ← pow_mul, show a*(N-a)*2 = 2*a*(N-a) by ring] at h
  have hh := Finset.sum_le_sum (s := univ) (fun f _ => h f)
  rw [← mul_sum, gram_ordered_minors, gram_ordered_minors] at hh
  have hn : (0:ℝ) < Fintype.card (Equiv.Perm (Fin a)) := by exact_mod_cast Fintype.card_pos
  rwa [mul_left_comm (max 1 ‖z‖ ^ _) _ _, mul_le_mul_iff_right₀ hn] at hh

end Dobrowolski
