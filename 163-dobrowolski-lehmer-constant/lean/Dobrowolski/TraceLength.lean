import Dobrowolski.Auxiliary
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

namespace Dobrowolski.TraceLength

open Dobrowolski.Auxiliary Finset Real NumberField

def horner {A : Type*} [Ring A] (p : List ℤ) (x : A) : A :=
  p.foldr (fun (a : ℤ) z => (a:A)+x*z) 0

def weightedValue {A : Type*} [CommRing A] (t : Terms) (y : A) : A :=
  (t.map fun (w,p) => (horner p y)^w).prod

private theorem map_horner {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (p : List ℤ) (x : A) :
    f (horner p x) = horner p (f x) := by
  induction p with
  | nil => simp [horner]
  | cons a p ih =>
    change f ((a:A)+x*horner p x) = (a:B)+f x*horner p (f x)
    rw [map_add, map_intCast, map_mul, ih]

private theorem map_weight {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : Terms) (x : A) : f (weightedValue t x) = weightedValue t (f x) := by
  induction t with
  | nil => simp [weightedValue]
  | cons a t ih =>
    obtain ⟨w,p⟩ := a
    change f (horner p x ^ w * weightedValue t x) = _
    rw [map_mul, map_pow, map_horner, ih]
    rfl

private theorem real_horner (p : List ℤ) (y : ℝ) : horner p y = poly p y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (a:ℝ)+y*horner p y = (a:ℝ)+y*poly p y
    rw [ih]

private theorem abs_real_weight (t : Terms) (y : ℝ) :
    |weightedValue t y| = product t y := by
  induction t with
  | nil => simp [weightedValue, product]
  | cons a t ih =>
    obtain ⟨w,p⟩ := a
    change |horner p y ^ w * weightedValue t y| = |poly p y|^w * product t y
    rw [abs_mul, abs_pow, ih, real_horner]

private theorem horner_majorized (p : List ℤ) (z : ℂ) :
    ‖horner p z‖ ≤ poly (p.map abs) ‖z‖ := by
  induction p with
  | nil => simp [horner,poly]
  | cons a p ih =>
    change ‖(a:ℂ)+z*horner p z‖ ≤ ((|a|:ℤ):ℝ)+‖z‖*poly (p.map abs) ‖z‖
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, Complex.norm_intCast, Int.cast_abs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih (norm_nonneg z)) _

private theorem complex_weight (t : Terms) (z : ℂ) :
    ‖weightedValue t z‖ ≤ product (t.map (fun (w,p) => (w,p.map abs))) ‖z‖ := by
  induction t with
  | nil => simp [weightedValue,product]
  | cons a t ih =>
    obtain ⟨w,p⟩ := a
    change ‖horner p z ^ w * weightedValue t z‖ ≤
      |poly (p.map abs) ‖z‖|^w * product _ ‖z‖
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      ((horner_majorized p z).trans (le_abs_self _)) _) ih (norm_nonneg _) (by positivity)

private theorem local_real {z : ℂ} (hz : z.im = 0) :
    ‖weightedValue terms (z^2)‖ ≤ exp (1000*(‖z‖^2-1725/1000)) := by
  have he : z = (z.re:ℂ) := Complex.ext (by simp) (by simp [hz])
  have hs : z^2 = (Complex.ofRealHom) (‖z‖^2) := by
    conv_lhs => rw [he, ← Complex.ofReal_pow]
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  rw [hs, ← map_weight]
  change ‖((weightedValue terms (‖z‖^2):ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_real_weight]
  exact real_aux_bound (sq_nonneg _)

private theorem local_complex (z : ℂ) :
    ‖weightedValue terms (z^2)‖ ≤ exp (1000*(‖z‖^2+340/1000)) := by
  have h := complex_weight terms (z^2)
  rw [norm_pow] at h
  exact h.trans (by simpa [absoluteTerms,neg_div,sub_neg_eq_add] using complex_aux_bound (sq_nonneg ‖z‖))

variable {K : Type*} [Field K] [NumberField K]

private theorem embeddings_log_nonneg (u : 𝓞 K) (hu : u ≠ 0) :
    0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, log ‖σ (u:K)‖ := by
  classical
  have hn : (1:ℝ) ≤ |(Algebra.norm ℚ (u:K):ℚ)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hu)
  have he := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (u:K))
  rw [norm_prod, eq_ratCast, Complex.norm_ratCast] at he
  rw [← Real.log_prod]
  · apply Real.log_nonneg
    rw [← he]
    simpa only [Rat.cast_abs] using hn
  · intro σ _
    exact norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr ((Subalgebra.coe_eq_zero _).not.mpr hu))

/-- The nonzero integral norm gives the uncolored squared-length floor. -/
theorem integer_length (x : 𝓞 K) (hx : x ≠ 0) :
    (Fintype.card (K →ₐ[ℚ] ℂ):ℝ) ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (x:K)‖^2 := by
  classical
  have h := embeddings_log_nonneg x hx
  have hσ (σ : K →ₐ[ℚ] ℂ) : σ (x:K) ≠ 0 := (map_ne_zero σ).mpr ((Subalgebra.coe_eq_zero _).not.mpr hx)
  have hh := sum_le_sum (s := (univ : Finset (K →ₐ[ℚ] ℂ))) (fun σ _ =>
    log_le_sub_one_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hσ σ))))
  simp only [log_pow, Nat.cast_ofNat, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hh
  exact sub_nonneg.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h).trans hh)

/-- Squared length of an algebraic integer in the scaled Minkowski embedding.
Any set of embeddings known to be real on this element may be used. -/
theorem trace_length (x : 𝓞 K) (hx : x ≠ 0)
    (hu : weightedValue terms (x^2) ≠ 0) (r : Finset (K →ₐ[ℚ] ℂ))
    (hr : ∀ σ ∈ r, (σ (x:K)).im = 0) :
    max (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ)
      ((1725/1000:ℝ)*r.card - (340/1000:ℝ)*(Fintype.card (K →ₐ[ℚ] ℂ)-r.card)) ≤
      ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (x:K)‖^2 := by
  classical
  let u := weightedValue terms (x^2)
  have ne_image (a : 𝓞 K) (ha : a ≠ 0) (σ : K →ₐ[ℚ] ℂ) : σ (a:K) ≠ 0 :=
    (map_ne_zero σ).mpr ((Subalgebra.coe_eq_zero _).not.mpr ha)
  have hval (σ : K →ₐ[ℚ] ℂ) : σ (u:K) = weightedValue terms ((σ (x:K))^2) := by
    let f := σ.toRingHom.comp (algebraMap (𝓞 K) K)
    change f (weightedValue terms (x^2)) = _
    rw [map_weight, map_pow]
    rfl
  apply max_le
  · exact integer_length x hx
  · have h := embeddings_log_nonneg u hu
    have hh (σ : K →ₐ[ℚ] ℂ) : log ‖σ (u:K)‖ ≤
        1000*(‖σ (x:K)‖^2 - if σ ∈ r then 1725/1000 else -340/1000) := by
      apply (log_le_iff_le_exp (norm_pos_iff.mpr (ne_image u hu σ))).mpr
      rw [hval]
      split
      · exact local_real (hr _ ‹_›)
      · simpa [neg_div,sub_neg_eq_add] using local_complex (σ (x:K))
    have ht := sum_le_sum (s := univ) (fun σ _ => hh σ)
    simp only [← mul_sum, sum_sub_distrib, sum_ite, sum_const, nsmul_eq_mul,
      filter_mem_eq_inter, univ_inter] at ht
    have hcard : (univ.filter (fun σ => σ ∉ r)).card = Fintype.card (K →ₐ[ℚ] ℂ)-r.card := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ r), card_univ]
    rw [hcard, Nat.cast_sub (Finset.card_le_univ r)] at ht
    linarith

/-- Each polynomial is included just once when counting exceptions. -/
def zeroTest {A : Type*} [CommRing A] (t : Terms) (y : A) : A :=
  (t.map fun a => horner a.2 y).prod

private theorem map_zeroTest {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (t : Terms) (x : A) : f (zeroTest t x) = zeroTest t (f x) := by
  induction t with
  | nil => simp [zeroTest]
  | cons a t ih =>
    change f (horner a.2 x * zeroTest t x) = _
    rw [map_mul, map_horner, ih]
    rfl

private theorem weight_ne_zero {A : Type*} [CommRing A] [IsDomain A] (t : Terms) (y : A)
    (hy : zeroTest t y ≠ 0) : weightedValue t y ≠ 0 := by
  induction t with
  | nil => simp [weightedValue]
  | cons a t ih =>
    obtain ⟨w,p⟩ := a
    change horner p y * zeroTest t y ≠ 0 at hy
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hy)) (ih (right_ne_zero_of_mul hy))

open Polynomial

private theorem eval_test {A : Type*} [CommRing A] (x : A) :
    (zeroTest terms ((X : A[X])^2)).eval x = zeroTest terms (x^2) := by
  change evalRingHom x (zeroTest terms _) = _
  rw [map_zeroTest, map_pow]
  simp

private theorem degree_horner {A : Type*} [CommRing A] [IsDomain A] (p : List ℤ) :
    (horner p ((X : A[X])^2)).natDegree ≤ 2*(p.length-1) := by
  induction p with
  | nil => simp [horner]
  | cons a p ih =>
    cases p with
    | nil =>
      change ((a:A[X])+X^2*0).natDegree ≤ 0
      rw [mul_zero,add_zero, ← map_intCast (Polynomial.C : A →+* A[X]) a, natDegree_C]
    | cons b p =>
      change ((a:A[X])+X^2*horner (b::p) (X^2)).natDegree ≤ _
      rw [← map_intCast (Polynomial.C : A →+* A[X]), natDegree_C_add]
      apply natDegree_mul_le.trans
      simp only [natDegree_X_pow, List.length_cons] at ih ⊢
      omega

private theorem degree_test {A : Type*} [CommRing A] [IsDomain A] (t : Terms) :
    (zeroTest t ((X : A[X])^2)).natDegree ≤ (t.map fun a => 2*(a.2.length-1)).sum := by
  induction t with
  | nil => simp [zeroTest]
  | cons a t ih =>
    change (horner a.2 (X^2) * zeroTest t ((X:A[X])^2)).natDegree ≤ _
    exact natDegree_mul_le.trans (Nat.add_le_add (degree_horner a.2) ih)

/-- The same at most forty exceptional differences work throughout a
characteristic-zero domain, including the ring of integers of a trace field. -/
theorem exceptional_set (A : Type*) [CommRing A] [IsDomain A] [CharZero A] :
    ∃ e : Finset A, e.card ≤ 40 ∧ (∀ x ∈ e, -x ∈ e) ∧
      ∀ x ∉ e, weightedValue terms (x^2) ≠ 0 := by
  classical
  let p := zeroTest terms ((X : A[X])^2)
  have h16 : zeroTest terms (16:ℤ) ≠ 0 := by decide +kernel
  have hp : p ≠ 0 := by
    intro he
    have hh := congrArg (Polynomial.eval (4:A)) he
    change (zeroTest terms ((X:A[X])^2)).eval 4 = (0:A[X]).eval 4 at hh
    rw [eval_test, eval_zero, show (4:A)^2 = (Int.castRingHom A) 16 by norm_num,
      ← map_zeroTest] at hh
    exact h16 ((Int.castRingHom A).injective_int (hh.trans (map_zero _).symm))
  let e := p.roots.toFinset
  have hm (x : A) : x ∈ e ↔ zeroTest terms (x^2) = 0 := by
    change x ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_test]
  refine ⟨e, ?_, ?_, ?_⟩
  · have hd : (terms.map fun a => 2*(a.2.length-1)).sum = 40 := by decide
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans ((degree_test terms).trans hd.le))
  · intro x hx
    apply (hm (-x)).mpr
    simpa only [even_two.neg_pow] using (hm x).mp hx
  · exact fun x hx => weight_ne_zero _ _ ((hm x).not.mp hx)

end Dobrowolski.TraceLength
