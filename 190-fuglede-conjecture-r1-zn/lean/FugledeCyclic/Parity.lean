import FugledeCyclic.Odd

namespace FugledeCyclic
open Finset
variable {N M p n m v s t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Erase the odd part of t in one step. -/
theorem project_odd_part (he : N = M*t) (hm : M.Coprime t)
    (hk : t.Coprime A.card) (h : IsSpectralPair N A B)
    [NeZero (M * 2^padicValNat 2 t)] : Projects (M * 2^padicValNat 2 t) A B := by
  let e := 2^padicValNat 2 t
  let u := t.divMaxPow 2
  have ht : t ≠ 0 := right_ne_zero_of_mul (he ▸ NeZero.ne N : M*t ≠ 0)
  have he' : e*u = t := Nat.pow_padicValNat_mul_divMaxPow 2 t
  have hu : u ∣ t := ⟨e,by rw [mul_comm,he']⟩
  have ho : ¬2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) ht
  have hc : e.Coprime u := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left _
  exact project_odd (show N = M*e*u by rw [he,mul_assoc,he'])
    ((hm.of_dvd_right hu).mul_left hc) ho (hk.of_dvd_left hu) h

theorem IsSpectralPair.inj_power (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*M) (hk : (p^n).Coprime A.card) :
    Set.InjOn (red (N := N) M) ↑A := by
  intro x hx y hy heq
  by_contra hne
  obtain ⟨j,hj,_⟩ := h.sameFiber hp he hx hy hne ((red_eq_iff ..).mp heq)
  have h₁ := (mem_Icc.mp (pureZeroLevels_subset p n B hj))
  have hn : n ≠ 0 := by omega
  have hc : p.Coprime A.card := hk.of_dvd_left (dvd_pow_self _ hn)
  have hzero := padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hc)
  have hle := pureZeroLevels_card_le hp (show p^n ∣ N from ⟨M,he⟩) h.symm.1
  have hpos := card_pos.mpr (show (pureZeroLevels N p n B).Nonempty from ⟨j,hj⟩)
  rw [← h.2.1,hzero] at hle
  omega

theorem IsSpectralPair.inj_coprime (h : IsSpectralPair N A B)
    (he : N = M*t) (hm : M.Coprime t) (hk : t.Coprime A.card) :
    Set.InjOn (red (N := N) M) ↑A := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (he ▸ NeZero.pos N : 0 < M*t)
  have : NeZero M := ⟨hM.ne'⟩
  let e := 2^padicValNat 2 t
  have : NeZero (M*e) := ⟨(Nat.mul_pos hM (pow_pos (by decide : 0<2) _)).ne'⟩
  have hh := project_odd_part he hm hk h
  have hf := hh.2.2.inj_power Nat.prime_two (mul_comm M e)
    (by rw [card_image_of_injOn hh.1]; exact hk.of_dvd_left pow_padicValNat_dvd)
  intro x hx y hy hxy
  apply hh.1 hx hy
  apply hf (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [red_red (dvd_mul_right ..),red_red (dvd_mul_right ..),hxy]

theorem theoremB_projection_injective (hcop : p.Coprime (s*t)) (hst : s.Coprime t)
    [NeZero (p^n*s*t)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    Set.InjOn (red (N := p^n*s*t) (p^n*s)) ↑A ∧
    Set.InjOn (red (N := p^n*s*t) (p^n*s)) ↑B := by
  have hpt := (Nat.coprime_mul_iff_right.mp hcop).2
  have hm := (hpt.pow_left n).mul_left hst
  have hc : t.Coprime A.card := by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm
  exact ⟨h.inj_coprime rfl hm hc,h.symm.inj_coprime rfl hm (h.2.1 ▸ hc)⟩

theorem IsSpectralPair.level_count (h : IsSpectralPair N A B) (hp : p.Prime)
    (he : N = p^n*s*t) (hcop : p.Coprime (s*t)) (hst : s.Coprime t)
    (hk : A.card = p^v*s) (hlt : 2^padicValNat 2 t < p) :
    (pureZeroLevels N p n B).card = v := by
  obtain ⟨hps,hpt⟩ := Nat.coprime_mul_iff_right.mp hcop
  have hs : 0 < s := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right
    (he ▸ NeZero.pos N : 0 < p^n*s*t))
  have hn : p^n ∣ N := ⟨s*t,he.trans (mul_assoc ..)⟩
  have hl := pureZeroLevels_card_le hp hn h.symm.1
  rw [← h.2.1,hk,valuation_mul_pow hp hps hs.ne'] at hl
  apply le_antisymm hl
  let e := 2^padicValNat 2 t
  have he' : e*t.divMaxPow 2 = t := Nat.pow_padicValNat_mul_divMaxPow ..
  have : NeZero (p^n*s*e) := ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hs)
    (pow_pos (by decide : 0<2) _)).ne'⟩
  have hm := (hpt.pow_left n).mul_left hst
  have hc : t.Coprime A.card := by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm
  have hh := project_odd_part he hm hc h
  have hN : N = t.divMaxPow 2 * (p^n*s*e) := by
    rw [mul_comm (t.divMaxPow 2),mul_assoc,he',he]
  have hM : p^n ∣ p^n*s*e := by rw [mul_assoc]; exact dvd_mul_right ..
  have hb := hh.2.2.fiberBound hp (mul_assoc (p^n) s e)
    (hps.mul_right (hpt.of_dvd_right pow_padicValNat_dvd))
  rw [card_image_of_injOn hh.1,red_levels hN hM hh.2.1,hk] at hb
  by_contra! hlt'
  have hg := Nat.pow_le_pow_right hp.pos (show (pureZeroLevels N p n B).card+1 ≤ v from hlt')
  rw [pow_succ] at hg
  have hg' := Nat.mul_le_mul_right s hg
  have ht : p^(pureZeroLevels N p n B).card * (s*e) <
      p^(pureZeroLevels N p n B).card * p * s := by
    rw [mul_assoc _ p s,mul_comm p s]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt hs) (pow_pos hp.pos _)
  exact ht.not_ge (hg'.trans hb)

end FugledeCyclic
