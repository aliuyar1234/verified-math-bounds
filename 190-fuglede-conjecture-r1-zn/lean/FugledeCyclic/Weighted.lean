import FugledeCyclic.Reduction

namespace FugledeCyclic
open Finset
variable {N p n m r : ℕ} [NeZero N] {A : Finset (ZMod N)}

theorem order_mod {z a b : ZMod N} (ho : addOrderOf z = r) :
    (a-b)*z = 0 ↔ red r a = red r b := by
  rw [← ho,red_eq_iff,sub_mul,sub_eq_zero,← ZMod.natCast_zmod_val a,
    ← ZMod.natCast_zmod_val b]
  simp only [ZMod.natCast_zmod_val]
  have h (x : ZMod N) : x*z = x.val • z := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val]
  rw [h a,h b]
  exact ⟨fun h => by
    rw [Nat.modEq_iff_dvd,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul, natCast_zsmul,
      natCast_zsmul, h,sub_self], fun h => by
    rw [Nat.modEq_iff_dvd,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul, natCast_zsmul,
      natCast_zsmul, sub_eq_zero] at h
    exact h.symm⟩

theorem char_orth_order {z a b : ZMod N} (ho : addOrderOf z = r) :
    ∑ l ∈ range r, charPair N (a-b) (l • z) = if red r a = red r b then (r : ℂ) else 0 := by
  simp only [charPair_std,mul_smul_comm,AddChar.map_nsmul_eq_pow]
  by_cases h : red r a = red r b
  · simp [h,(order_mod ho).mpr h]
  have hne : ZMod.stdAddChar ((a-b)*z) ≠ 1 :=
    fun e => h ((order_mod ho).mp (ZMod.injective_stdAddChar (e.trans
      (ZMod.stdAddChar.map_zero_eq_one).symm)))
  have he : ZMod.stdAddChar ((a-b)*z)^r = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,← mul_smul_comm,← ho,addOrderOf_nsmul_eq_zero,
      mul_zero,AddChar.map_zero_eq_one]
  simp only [h,↓reduceIte]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul,he,sub_self] :
    (∑ l ∈ range r, ZMod.stdAddChar ((a-b)*z)^l) *
      (ZMod.stdAddChar ((a-b)*z)-1) = 0)).resolve_right (sub_ne_zero.mpr hne)

def fiber (A : Finset (ZMod N)) (r : ℕ) (b : ZMod N) :=
  A.filter fun a => red r a = red r b

theorem fiber_fourier {z : ZMod N} (ho : addOrderOf z = r) (b y : ZMod N) :
    (r : ℂ) * ∑ a ∈ fiber A r b, charPair N a y =
    ∑ l ∈ range r, charPair N (-b) (l • z) * ∑ a ∈ A, charPair N a (y+l • z) := by
  simp only [fiber,sum_filter,mul_sum]
  rw [sum_comm (s := range r)]
  refine sum_congr rfl fun a _ => ?_
  have h (l : ℕ) : charPair N (-b) (l • z) * charPair N a (y+l • z) =
      charPair N (a-b) (l • z) * charPair N a y := by
    simp only [charPair_std,← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h,← sum_mul,char_orth_order ho]
  split <;> simp

omit [NeZero N] in
theorem unit_twist (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) {l : ℕ} (hl : ¬p ∣ l) : (p^n+m*l).Coprime N := by
  rw [he,Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left]
  refine ⟨hm.pow_left n, Nat.Coprime.pow_right n (Nat.Coprime.symm
    (hp.coprime_iff_not_dvd.mpr ?_))⟩
  intro hd
  have hh : p ∣ m*l := (Nat.dvd_add_iff_right (dvd_pow_self p hn.ne')).mpr hd
  exact hl ((hp.dvd_mul.mp hh).resolve_left (hp.coprime_iff_not_dvd.mp hm))

theorem vanish_twist (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) {l : ℕ} (hl : ¬p ∣ l)
    {x : ZMod N} (hz : ∑ a ∈ A, charPair N a x = 0) :
    ∑ a ∈ A, charPair N a ((p^n) • x + l • (m • x)) = 0 := by
  rw [smul_comm l m,← mul_smul,← add_smul]
  exact vanish_unit A x (unit_twist hp he hm hn hl) hz

theorem weighted_child (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) {x b c : ZMod N} (hz : ∑ a ∈ A, charPair N a x = 0)
    (ho : addOrderOf (m • x) = p*r) (hbc : red r b = red r c) :
    ∑ a ∈ fiber A (p*r) b, charPair N a ((p^n) • x) =
    ∑ a ∈ fiber A (p*r) c, charPair N a ((p^n) • x) := by
  have hr : 0 < p*r := ho ▸ addOrderOf_pos _
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (↑(p*r) : ℂ) ≠ 0)
  rw [fiber_fourier ho,fiber_fourier ho]
  refine sum_congr rfl fun l _ => ?_
  by_cases hd : p ∣ l
  · obtain ⟨k,rfl⟩ := hd
    have hpo : addOrderOf (p • (m • x)) = r := by
      rw [addOrderOf_nsmul_of_dvd hp.ne_zero (by rw [ho]; exact dvd_mul_right ..),ho,
        Nat.mul_div_cancel_left _ hp.pos]
    have h := (order_mod hpo).mpr hbc
    rw [sub_mul,sub_eq_zero] at h
    simp only [charPair_std,mul_comm p k,mul_smul,neg_mul,mul_smul_comm k,h]
  · rw [vanish_twist hp he hm hn hd hz,mul_zero,mul_zero]


theorem aux_order (he : N = m*p^n) (x : ZMod N) : addOrderOf (m • x) ∣ p^n := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← mul_smul,mul_comm,← he,
    ← addOrderOf_dvd_iff_nsmul_eq_zero]
  exact order_dvd_N x

theorem weighted_parent (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hn : 0 < n) {x : ZMod N} (hz : ∑ a ∈ A, charPair N a x = 0)
    {j : ℕ} (ho : ¬addOrderOf (m • x) ∣ p^j) (b : ZMod N) :
    ∑ a ∈ fiber A (p^j) b, charPair N a ((p^n) • x + m • x) = 0 := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (aux_order he x)
  rw [hi,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at ho
  have hf : addOrderOf ((p^(i-j)) • (m • x)) = p^j := by
    rw [addOrderOf_nsmul_of_dvd (pow_pos hp.pos _).ne' (by rw [hi]; exact pow_dvd_pow _ (by omega)),
        hi,Nat.pow_div (by omega) hp.pos, Nat.sub_sub_self (by omega)]
  apply mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0))
  rw [mul_zero,← Nat.cast_pow, fiber_fourier hf]
  refine sum_eq_zero fun l _ => ?_
  have hl : ¬ p ∣ 1+l*p^(i-j) := by
    have hd : p ∣ l*p^(i-j) := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr h)
  have hh := vanish_twist hp he hm hn hl hz
  rw [add_smul, one_smul,mul_smul,← add_assoc] at hh
  rw [hh,mul_zero]

end FugledeCyclic
