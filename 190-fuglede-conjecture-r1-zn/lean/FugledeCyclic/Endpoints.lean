import FugledeCyclic.Parity

namespace FugledeCyclic
open Finset
variable {N M p n m v s t : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

theorem Projects.of_full (he : N = M*t) (hm : M.Coprime t)
    (hk : A.card = M) (h : IsSpectralPair N A B) : Projects M A B := by
  have ha := h.inj_coprime he hm (by rw [hk]; exact hm.symm)
  have hb := h.symm.inj_coprime he hm (by rw [← h.2.1,hk]; exact hm.symm)
  refine ⟨ha,hb,h.1.image _,?_,?_⟩
  · rw [card_image_of_injOn ha,card_image_of_injOn hb,h.2.1]
  · have hu : A.image (red M) = univ := eq_univ_of_card _
      (by rw [card_image_of_injOn ha,hk,ZMod.card])
    rw [hu]
    intro x _ y _ hne
    exact charPair_sum _ (sub_ne_zero.mpr hne)

theorem endpoint_complement (hp : p.Prime) (he : N = p^n*s*t)
    (hm : p.Coprime (s*t)) (hst : s.Coprime t)
    (hk : A.card = s ∨ A.card = p^n*s) (h : IsSpectralPair N A B) :
    TilesWith N A (coreComplement N p n s (pureZeroLevels N p n B)) := by
  obtain ⟨hps,hpt⟩ := Nat.coprime_mul_iff_right.mp hm
  rcases hk with hk|hk
  · have hc : s.Coprime (p^n*t) := (hps.symm.pow_right _).mul_right hst
    have he' : N = s*(p^n*t) := by rw [he]; ac_rfl
    have hi := h.inj_coprime he' hc (by rw [hk]; exact hc.symm)
    have hne : ¬p ∣ B.card := by
      rw [← h.2.1,hk]; exact hp.coprime_iff_not_dvd.mp hps
    have hl := pureZeroLevels_card_le hp
      (show p^n ∣ N from ⟨s*t,he.trans (mul_assoc ..)⟩) h.symm.1
    rw [padicValNat.eq_zero_of_not_dvd hne] at hl
    apply Separated.tiles hp (he.trans (mul_assoc ..)) hm (pureZeroLevels_subset ..)
      (by rw [Nat.eq_zero_of_le_zero hl,pow_zero,one_mul,hk])
    intro a ha b hb hne hab
    exact (hne (hi ha hb ((red_eq_iff ..).mpr hab))).elim
  · have : NeZero (p^n*s) := ⟨hk ▸ (card_pos.mpr h.1).ne'⟩
    exact (Projects.of_full he ((hpt.pow_left _).mul_left hst) hk h).complement hp he hm
      (by rw [hk]; exact dvd_mul_left ..)

theorem theoremB_endpoints (hp : p.Prime) (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) [NeZero (p^n*s*t)] {A : Finset (ZMod (p^n*s*t))}
    (hk : A.card = s ∨ A.card = p^n*s) :
    IsSpectral (p^n*s*t) A ↔ Tiles (p^n*s*t) A := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨_,endpoint_complement hp rfl hcop hst hk h⟩
  · rcases hk with h|h
    · exact theoremB_tile_to_spectral hp (Nat.zero_le n) hst hcop (by simpa using h)
    · exact theoremB_tile_to_spectral hp le_rfl hst hcop h

theorem theoremA_common_complement_endpoints (hp : p.Prime) (hm : Squarefree m)
    (hcop : p.Coprime m) [NeZero (p^n*m)] {A B : Finset (ZMod (p^n*m))}
    (h : IsSpectralPair (p^n*m) A B) (hj : (pureZeroLevels _ p n B).card = 0 ∨
      (pureZeroLevels _ p n B).card = n) :
    TilesWith (p^n*m) A (commonComplementA p n m B) := by
  let s := Nat.gcd B.card m
  let t := m/s
  have hs : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hm' : Squarefree (s*t) := hs.symm ▸ hm
  have hc : p.Coprime (s*t) := hs.symm ▸ hcop
  have he : p^n*m = p^n*s*t := by rw [mul_assoc,hs]
  apply endpoint_complement hp he hc (Nat.coprime_of_squarefree_mul hm') _ h
  have hk := h.size_formula hp rfl hm hcop
  rw [h.2.1] at hk ⊢
  rcases hj with hj|hj
  · left; rw [hj,pow_zero,one_mul] at hk; exact hk
  · right; rw [hj] at hk; exact hk

theorem theoremA_n_one (hp : p.Prime) (hm : Squarefree m) (hcop : p.Coprime m)
    [NeZero (p^1*m)] (A : Finset (ZMod (p^1*m))) :
    IsSpectral (p^1*m) A ↔ Tiles (p^1*m) A := by
  refine ⟨?_,theoremA_tile_to_spectral hp hm hcop⟩
  rintro ⟨B,h⟩
  have hle : (pureZeroLevels _ p 1 B).card ≤ 1 := by
    simpa [Nat.card_Icc] using card_le_card (pureZeroLevels_subset p 1 B)
  exact ⟨_,theoremA_common_complement_endpoints hp hm hcop h (by omega)⟩

end FugledeCyclic
