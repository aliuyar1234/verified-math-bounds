import FugledeCyclic.Reduction

namespace FugledeCyclic
open Finset
variable {N p m : ℕ} [NeZero N] [NeZero p] {A B : Finset (ZMod N)}

def cut (p : ℕ) (A : Finset (ZMod N)) (t : ZMod p) :=
  A.filter fun a => red p a = t

noncomputable def partialGram (p : ℕ) (A : Finset (ZMod N)) (t : ZMod p) (x : ZMod N) : ℂ :=
  ∑ a ∈ cut p A t, charPair N a (p • x)

omit [NeZero N] in
theorem sum_partialGram (A : Finset (ZMod N)) (x : ZMod N) :
    ∑ t : ZMod p, partialGram p A t x = ∑ a ∈ A, charPair N a (p • x) :=
  Finset.sum_fiberwise A (red p) _

omit [NeZero p] in
theorem same_block_zero (_hp : p.Prime) (he : N = m*p) (hm : p.Coprime m)
    {x y : ZMod N} (hr : red p x = red p y)
    (hz : ∑ a ∈ A, charPair N a (x-y) = 0) : ∑ a ∈ A, charPair N a (p • (x-y)) = 0 := by
  have hd := (order_dvd_iff_modEq (r := m) (s := p)
    (Nat.pos_of_mul_pos_right (he ▸ NeZero.pos N : 0 < m*p)) he).mpr
    ((red_eq_iff ..).mp hr)
  rw [charSum_zero_iff, addOrderOf_nsmul, (hm.symm.of_dvd_left hd).gcd_eq_one,
    Nat.div_one, ← charSum_zero_iff]
  exact hz

theorem cut_twist (he : N = m*p) (a x : ZMod N) (t l : ZMod p) :
    charPair N a (p • x) * charPair p l ((red p a - t)*red p x) =
    charPair N a ((p+m*l.val) • x) * charPair p l (-(t*red p x)) := by
  have hd : p ∣ N := by rw [he]; exact dvd_mul_left _ _
  rw [sub_mul, sub_eq_add_neg, charPair_add, ← mul_assoc, add_smul, charPair_add]
  have h : charPair N a ((m*l.val) • x) = charPair p l (red p a * red p x) := by
    rw [mul_smul,charPair_red he,red_eq hd (l.val • x),map_nsmul, ← red_eq hd,
      charPair_std,charPair_std,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_left_comm]
  rw [h]

theorem cut_weight (hp : p.Prime) (he : N = m*p) (hm : p.Coprime m)
    {x : ZMod N} (hx : red p x ≠ 0) (hz : ∑ a ∈ A, charPair N a x = 0) (t : ZMod p) :
    (p : ℂ) * partialGram p A t x = ∑ a ∈ A, charPair N a (p • x) := by
  have : Fact p.Prime := ⟨hp⟩
  have ho (a : ZMod N) :
      ∑ l : ZMod p, charPair p l ((red p a - t)*red p x) = if red p a = t then ↑p else 0 := by
    by_cases h : red p a = t
    · simp [h,ZMod.card]
    · rw [charPair_sum _ (mul_ne_zero (sub_ne_zero.mpr h) hx)]
      simp [h]
  have hcop (l : ZMod p) (hl : l ≠ 0) : (p+m*l.val).Coprime N := by
    rw [he,Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left]
    refine ⟨hm, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro hd
    have hh : p ∣ m*l.val := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
    have hl' := (hp.dvd_mul.mp hh).resolve_left (hp.coprime_iff_not_dvd.mp hm)
    exact hl (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hl')
  calc
    _ = ∑ a ∈ A, charPair N a (p • x) *
        ∑ l : ZMod p, charPair p l ((red p a - t)*red p x) := by
      unfold partialGram cut
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [ho]
      split <;> simp [mul_comm]
    _ = ∑ l : ZMod p, (∑ a ∈ A, charPair N a ((p+m*l.val) • x)) *
        charPair p l (-(t*red p x)) := by
      simp only [mul_sum, sum_mul, cut_twist he]
      rw [sum_comm]
    _ = _ := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp [charPair_std]
      · intro l _ hl
        rw [vanish_unit A x (hcop l hl) hz, zero_mul]
      · simp

end FugledeCyclic
