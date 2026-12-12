import FugledeCyclic.Balance
import Mathlib.LinearAlgebra.Trace

namespace FugledeCyclic
open Finset
variable {N p n m j : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem scaled_trace_dvd {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    {k d : ℕ} (hk : k ≠ 0) (hs : H * H = (k : ℂ) • H) (ht : H.trace = d) : k ∣ d := by
  let T := (k : ℂ)⁻¹ • H
  have hn : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have he : T*T = T := by
    unfold T
    rw [Matrix.smul_mul,Matrix.mul_smul,hs,inv_smul_smul₀ hn]
  have hi : IsIdempotentElem (Matrix.toLin' T) := by
    change Matrix.toLin' T ∘ₗ Matrix.toLin' T = _
    rw [← Matrix.toLin'_mul,he]
  have hh := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  rw [Matrix.trace_toLin'_eq,show T = _ from rfl,Matrix.trace_smul,ht,smul_eq_mul] at hh
  have heq := congrArg ((k : ℂ) * ·) hh
  rw [mul_inv_cancel_left₀ hn] at heq
  exact ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' T)),by exact_mod_cast heq⟩

theorem block_iff (_hp : p.Prime) (he : N = m*p^n) (hj : j ≤ n) (x y : ZMod N) :
    p^j • (m • (x-y)) = 0 ↔ red (p^(n-j)) x = red (p^(n-j)) y := by
  have hh : N = p^j*m*p^(n-j) := by
    rw [he,mul_comm (p^j) m,mul_assoc,← pow_add,Nat.add_sub_of_le hj]
  rw [← mul_smul,← addOrderOf_dvd_iff_nsmul_eq_zero,red_eq_iff]
  exact order_dvd_iff_modEq
    (Nat.pos_of_mul_pos_right (hh ▸ NeZero.pos N : 0 < p^j*m*p^(n-j))) hh

theorem rect_square (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) (hj : j ≤ n) (h : IsSpectralPair N A B) (a b : ZMod N)
    (x y : fiber B (p^(n-j)) b) :
    ∑ z : fiber B (p^(n-j)) b, piece A p n m j a (x.val-z.val) *
      piece A p n m j a (z.val-y.val) =
      (B.card : ℂ) * piece A p n m j a (x.val-y.val) := by
  let f := fun z : ZMod N => piece A p n m j a (x.val-z) * piece A p n m j a (z-y.val)
  have hc : ∑ z ∈ fiber B (p^(n-j)) b, f z = ∑ z ∈ B, f z := by
    apply sum_subset (filter_subset ..)
    intro z hz hne
    have hh : p^j • (m • (x.val-z)) ≠ 0 := fun hh =>
      hne (mem_filter.mpr ⟨hz,((block_iff hp he hj _ _).mp hh).symm.trans
        (mem_filter.mp x.property).2⟩)
    simp only [f,piece,hh,↓reduceIte,zero_mul]
  have hs := piece_mul hp he hm hn h a j j ⟨x.val,(mem_filter.mp x.property).1⟩
    ⟨y.val,(mem_filter.mp y.property).1⟩
  rw [max_self] at hs
  exact (sum_coe_sort _ f).trans (hc.trans ((sum_coe_sort _ f).symm.trans hs))

theorem cut_dvd (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) (hj : j ≤ n) (h : IsSpectralPair N A B) (a b : ZMod N) :
    B.card ∣ (fiber B (p^(n-j)) b).card * (fiber A (p^j) a).card := by
  let C := fiber B (p^(n-j)) b
  let H : Matrix C C ℂ := Matrix.of fun x y => piece A p n m j a (x.val-y.val)
  apply scaled_trace_dvd H (card_pos.mpr h.symm.1).ne'
  · ext x y
    exact rect_square hp he hm hn hj h a b x y
  · simp [Matrix.trace,H,piece,C]

end FugledeCyclic
