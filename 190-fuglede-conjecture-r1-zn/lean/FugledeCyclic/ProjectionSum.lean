import FugledeCyclic.Uniform
import FugledeCyclic.UnsignedBase

namespace FugledeCyclic
open Finset
variable {N s a p n m j : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

theorem layer_cancel [NeZero p] (hp : p.Prime) (hd : p^(j+1) ∣ N)
    (w : ZMod N → ℂ) {z : ZMod N} (ho : addOrderOf z = p^(j+1))
    (hh : ∀ f g : ZMod (p^j) → ZMod p,
      ∑ a ∈ layer B p j f, w a = ∑ a ∈ layer B p j g, w a) :
    ∑ a ∈ B, charPair N a z * w a = 0 := by
  have hd' := (pow_dvd_pow p (Nat.le_succ j)).trans hd
  rw [← sum_fiberwise B (red (p^j))]
  refine sum_eq_zero fun b _ => ?_
  have h₁ := fiber_children (A := B) (show p^j*p ∣ N by rwa [← pow_succ])
    (pow_pos hp.pos _) (b.val : ZMod N) (fun a => charPair N a z * w a)
  have heq : ∑ t : ZMod p, ∑ a ∈ fiber B (p^j*p) (child (p^j) (b.val : ZMod N) t),
      charPair N a z * w a = 0 := by
    rw [← pow_succ]
    simp only [fiber_phase (dvd_of_eq ho) _ w,selected_constant hd w hh b,← sum_mul,
      child_cancel hp.one_lt ho,zero_mul]
  rw [heq] at h₁
  simpa only [fiber,red_cast hd',ZMod.natCast_zmod_val] using h₁.symm

def PairRows (N m s : ℕ) [NeZero N] (A B : Finset (ZMod N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    ∑ b ∈ B, charPair N b (m • (x-y)) * charPair s (red s b) (red s (x-y)) = 0

theorem pairRows_zero (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (he' : m = s*2^a)
    (hs : ¬2 ∣ s) (ha : 0 < a) (hk : A.card = s) (h : IsSpectralPair N A B) :
    PairRows N m s A B := by
  intro x hx y hy hne
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp (aux_order he (x-y))
  cases i with
  | zero =>
    rw [pow_zero] at ho
    have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
    rw [one_smul] at hz
    have hs' : s ∣ m := ⟨_,he'⟩
    have hd := hs'.trans (show m ∣ N from ⟨_,he⟩)
    have hc := hm.of_dvd_right hs'
    have hn : N = s*(2^a*p^n) := by rw [he,he',mul_assoc]
    have hsc := ((Nat.prime_two.coprime_iff_not_dvd.mpr hs).symm.pow_right a).mul_right
      (hc.symm.pow_right n)
    have hi := h.inj_coprime hn hsc (by rw [hk]; exact hsc.symm)
    have hi' := h.symm.inj_coprime hn hsc (by rw [← h.2.1,hk]; exact hsc.symm)
    have hu : B.image (red s) = univ := eq_univ_of_card _
      (by rw [card_image_of_injOn hi',← h.2.1,hk,ZMod.card])
    have hv : red s (x-y) ≠ 0 := by
      rw [red_sub hd]
      exact sub_ne_zero.mpr fun e => hne (hi hx hy e)
    simp only [hz,charPair_zero,one_mul]
    have hh := charPair_sum _ hv
    rw [← hu,sum_image hi'] at hh
    exact hh
  | succ j =>
    have hd : p^(j+1) ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
    have hf : p^j • (m • (x-y)) ≠ 0 := by
      rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,ho,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      omega
    rw [← sum_fiberwise B (red (p^(j+1)))]
    refine sum_eq_zero fun b _ => ?_
    have heq : B.filter (fun z => red (p^(j+1)) z = b) =
        fiber B (p^(j+1)) (b.val : ZMod N) := by
      rw [fiber,red_cast hd,ZMod.natCast_zmod_val]
    rw [heq]
    rw [fiber_phase (dvd_of_eq ho),unsigned_fiber hp hp2 he hm he' hs ha hk h hx hy hf,mul_zero]

end FugledeCyclic
