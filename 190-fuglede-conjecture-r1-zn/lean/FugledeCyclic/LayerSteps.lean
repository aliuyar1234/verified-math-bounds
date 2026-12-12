import FugledeCyclic.Layers
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FugledeCyclic
open Finset
open scoped Matrix
variable {N p n m j i : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}
variable {x y : ZMod N}

omit [NeZero N] [NeZero p] in
theorem layer_step (f : ZMod (p^i) → ZMod p)
    (hx : x ∈ layer A p i f) (hy : y ∈ layer A p i f)
    (h : red (p^i) x = red (p^i) y) : red (p^(i+1)) x = red (p^(i+1)) y := by
  have hh := (mem_filter.mp hx).2.trans ((congrArg f h).trans (mem_filter.mp hy).2.symm)
  exact (red_eq_iff ..).mpr (modEq_step ((red_eq_iff ..).mp h)
    ((ZMod.natCast_eq_natCast_iff ..).mp hh))

omit [NeZero N] [NeZero p] in
theorem choose_layer (hx : x ∈ A) (hy : y ∈ A)
    (h : red (p^i) x = red (p^i) y → red (p^(i+1)) x = red (p^(i+1)) y) :
    ∃ f, x ∈ layer A p i f ∧ y ∈ layer A p i f := by
  let f : ZMod (p^i) → ZMod p := fun z =>
    if z = red (p^i) x then (x.val / p^i : ℕ) else (y.val / p^i : ℕ)
  refine ⟨f,mem_filter.mpr ⟨hx,by simp [f]⟩,mem_filter.mpr ⟨hy,?_⟩⟩
  by_cases he : red (p^i) y = red (p^i) x
  · have hh := (red_eq_iff ..).mp (h he.symm)
    rw [pow_succ] at hh
    simp only [f,he,↓reduceIte]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    rw [Nat.ModEq,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x.val]
    exact congrArg (· / p^i) (Eq.symm hh)
  · simp [f,he]

omit [NeZero p] in
theorem orth_card_le (hb : B.Nonempty)
    (ho : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∑ b ∈ B, charPair N b (i-j) = 0) :
    A.card ≤ B.card := by
  let H := fourierMatrix A B
  have hg : H * Hᴴ = (B.card : ℂ) • (1 : Matrix A A ℂ) := by
    ext x y
    rw [show H = fourierMatrix A B from rfl,rowGram,Matrix.smul_apply,Matrix.one_apply]
    by_cases h : x = y
    · subst y; simp
    · rw [ho _ x.property _ y.property (fun e => h (Subtype.ext e))]
      simp [h]
  have hn := (Nat.cast_ne_zero (R := ℂ)).mpr (card_pos.mpr hb).ne'
  have hh : H * ((B.card : ℂ)⁻¹ • Hᴴ) = 1 := by rw [Matrix.mul_smul,hg,inv_smul_smul₀ hn]
  have ht := (Matrix.rank_mul_le_left H ((B.card : ℂ)⁻¹ • Hᴴ)).trans H.rank_le_card_width
  rw [hh,Matrix.rank_one] at ht
  simpa using ht

omit [NeZero N] in
theorem layer_exact_card (f : ZMod (p^j) → ZMod p) {k : ℕ}
    (hc : p*k = A.card) (hl : ∀ g, (layer A p j g).card ≤ k) :
    (layer A p j f).card = k := by
  apply (hl f).eq_of_not_lt
  intro hn
  have hlt : ∑ t : ZMod p, (layer A p j (fun z => f z+t)).card < ∑ _ : ZMod p, k := by
    apply sum_lt_sum (fun _ _ => hl _)
    exact ⟨0,mem_univ _,by simpa using hn⟩
  rw [layers_card,sum_const,card_univ,ZMod.card,smul_eq_mul,hc] at hlt
  exact lt_irrefl _ hlt

theorem layer_pure (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hj : j+1 ∈ pureZeroLevels N p n B) (f : ZMod (p^j) → ZMod p)
    {z : ZMod N} (ho : addOrderOf z ∣ p^j)
    (hz : ∑ b ∈ B, charPair N b z = 0) :
    ∑ b ∈ layer B p j f, charPair N b z = 0 := by
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj)).2
  have hd : p^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _
  have hh (r : ℕ) (hr : addOrderOf z ∣ p^r) (b : ZMod N) :
      ∑ a ∈ fiber B (p^r) b, charPair N a z =
      ((fiber B (p^r) b).card : ℂ) * charPair N b z := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro a ha
    have hr' := ((red_eq_iff ..).mp (mem_filter.mp ha).2).of_dvd hr
    have ht := (order_mod (z := z) rfl).mpr ((red_eq_iff ..).mpr hr')
    rw [sub_mul,sub_eq_zero] at ht
    rw [charPair_std,charPair_std,ht]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
  rw [mul_zero,← hz,← layer_sum hd f,← fiber_total hd f,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hh _ (ho.trans (pow_dvd_pow _ (Nat.le_succ j))),hh _ ho,
    balanced_card hp he hm hj,Nat.cast_mul,mul_assoc]

end FugledeCyclic
