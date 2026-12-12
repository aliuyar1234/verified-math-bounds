import FugledeCyclic.Transfer

namespace FugledeCyclic
open Finset
variable {N p n m v s t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem small_separation (hp : p.Prime) (hp2 : 2 < p)
    (he : N = (s*t)*p^n) (hm : p.Coprime (s*t)) (hst : s.Coprime t)
    (hlt : t < p) (hk : A.card = p^v*s) (h : IsSpectralPair N A B) :
    Separated p n s (pureZeroLevels N p n B) A := by
  have hs : 0 < s := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (he ▸ NeZero.pos N : 0 < s*t*p^n))
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero (s*t) := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : s*t*p^n ≠ 0)⟩
  have hb : s*t < p*s := by rw [mul_comm p s]; exact Nat.mul_lt_mul_of_pos_left hlt hs
  have hk' := h.2.1.symm.trans hk
  have hc := (Nat.coprime_mul_iff_right.mp hm).1
  obtain ⟨B₀,hh⟩ := transfer hp hp2 he hm hc hb hk' (level_count_small hp he hm hc hb hk' h)
  intro x hx y hy hne hxy
  apply not_keep
  intro hkep
  obtain ⟨A₀,h₀,ha₀,hx₀,hy₀,hi⟩ := hh _ h x hx y hy hkep
  have hf := h₀.inj_coprime rfl hst (by rw [ha₀]; exact hst.symm)
  exact hne (hi (hf hx₀ hy₀ (by rw [red_red (dvd_mul_right ..),red_red (dvd_mul_right ..)]
                                exact (red_eq_iff ..).mpr hxy)))

theorem separationB (hp : p.Prime) (he : N = p^n*s*t)
    (hm : p.Coprime (s*t)) (hst : s.Coprime t)
    (hlt : 2^padicValNat 2 t < p) (hk : A.card = p^v*s) (h : IsSpectralPair N A B) :
    Separated p n s (pureZeroLevels N p n B) A := by
  obtain ⟨hps,hpt⟩ := Nat.coprime_mul_iff_right.mp hm
  have hs := Nat.pos_of_mul_pos_right (he ▸ NeZero.pos N : 0 < p^n*s*t)
  let e := 2^padicValNat 2 t
  have : NeZero (p^n*s*e) := ⟨(Nat.mul_pos hs (pow_pos (by decide : 0<2) _)).ne'⟩
  have hm' := (hpt.pow_left n).mul_left hst
  have hc : t.Coprime A.card := by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm
  have hh := project_odd_part he hm' hc h
  have hN : N = t.divMaxPow 2 * (p^n*s*e) := by
    rw [mul_comm (t.divMaxPow 2),mul_assoc,show e*t.divMaxPow 2 = t from
      Nat.pow_padicValNat_mul_divMaxPow ..,he]
  have hM : p^n ∣ p^n*s*e := by rw [mul_assoc]; exact dvd_mul_right ..
  have hd : s ∣ p^n*s*e := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  apply hh.lift_separated hM hd (pureZeroLevels_subset ..)
  rw [← red_levels hN hM hh.2.1]
  by_cases ho : e = 1
  · exact hh.2.2.separated hp (by unfold e at ho; rw [ho,mul_one]) hps
  · have hpos : 0 < e := pow_pos (by decide) _
    have hp2 : 2 < p := by change e < p at hlt; omega
    exact small_separation hp hp2 (by rw [mul_assoc,mul_comm (p^n)])
      (hps.mul_right (hpt.of_dvd_right pow_padicValNat_dvd))
      (hst.of_dvd_right pow_padicValNat_dvd) hlt (by rw [card_image_of_injOn hh.1,hk]) hh.2.2

theorem theoremB_common_complement (hp : p.Prime) (hm : p.Coprime (s*t))
    (hst : s.Coprime t) (hlt : 2^padicValNat 2 t < p)
    [NeZero (p^n*s*t)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    TilesWith (p^n*s*t) A (commonComplementB p n s t B) := by
  apply Separated.tiles hp (mul_assoc ..) hm (pureZeroLevels_subset ..) _
    (separationB hp rfl hm hst hlt hk h)
  rw [h.level_count hp rfl hm hst hk hlt,hk]

theorem theoremB (hp : p.Prime) (hv : v ≤ n) (_hs : 1 ≤ s) (_ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s*t)) (hlt : 2^padicValNat 2 t < p)
    [NeZero (p^n*s*t)] (A : Finset (ZMod (p^n*s*t))) (_ha : A.Nonempty)
    (hk : A.card = p^v*s) : IsSpectral (p^n*s*t) A ↔ Tiles (p^n*s*t) A := by
  refine ⟨?_,theoremB_tile_to_spectral hp hv hst hm hk⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremB_common_complement hp hm hst hlt hk h⟩

theorem two_part_lt (hp : p.Prime) (ht : Squarefree t) (hc : p.Coprime t) :
    2^padicValNat 2 t < p := by
  by_cases h : 2 ∣ t
  · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by
      rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hc h)
    have hle : padicValNat 2 t ≤ 1 := by
      by_contra! hle
      have hh := (pow_dvd_pow 2 (show 2 ≤ padicValNat 2 t from hle)).trans pow_padicValNat_dvd
      exact Nat.squarefree_iff_prime_squarefree.mp ht 2 Nat.prime_two (by rwa [pow_two] at hh)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hle) (by simpa)
  · rw [padicValNat.eq_zero_of_not_dvd h,pow_zero]; exact hp.one_lt

theorem theoremA_common_complement (hp : p.Prime) (_hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p^n*m)] (B A : Finset (ZMod (p^n*m)))
    (h : IsSpectralPair (p^n*m) A B) : TilesWith (p^n*m) A (commonComplementA p n m B) := by
  let s := Nat.gcd B.card m
  let t := m/s
  have hs : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : p^n*m = p^n*s*t := by rw [mul_assoc,hs]
  have hm' : Squarefree (s*t) := hs.symm ▸ hm
  have hc : p.Coprime (s*t) := hs.symm ▸ hcop
  have hst := Nat.coprime_of_squarefree_mul hm'
  have ht := ((Nat.squarefree_mul hst).mp hm').2
  have hk : A.card = p^(pureZeroLevels _ p n B).card*s := by
    have hh := h.size_formula hp rfl hm hcop
    exact hh.trans (by unfold s; rw [h.2.1])
  exact Separated.tiles hp (he.trans (mul_assoc ..)) hc (pureZeroLevels_subset ..) hk
    (separationB hp he hc hst (two_part_lt hp ht (Nat.coprime_mul_iff_right.mp hc).2) hk h)

theorem theoremA (hp : p.Prime) (hn : 1 ≤ n) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p^n*m)] (A : Finset (ZMod (p^n*m))) (_ha : A.Nonempty) :
    IsSpectral (p^n*m) A ↔ Tiles (p^n*m) A := by
  refine ⟨?_,theoremA_tile_to_spectral hp hm hcop⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremA_common_complement hp hn hm hcop B A h⟩

end FugledeCyclic
