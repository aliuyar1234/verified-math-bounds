import FugledeCyclic.Frequencies
import FugledeCyclic.Dilation

namespace FugledeCyclic
open Finset
variable {N p n v s t m : ℕ} [NeZero N] {A D : Finset (ZMod N)}

theorem spectral_of_family {ι : Type} [Fintype ι] (hA : A.Nonempty)
    (b : ι → ZMod N) (hc : A.card = Fintype.card ι) (hi : Function.Injective b)
    (hz : ∀ i j, i ≠ j → ∑ x ∈ A, charPair N x (b i - b j) = 0) : IsSpectral N A := by
  refine ⟨univ.image b,hA,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,hc]
  intro y hy z hzz hyz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hzz
  exact hz i j (fun e => hyz (congrArg b e))

theorem tile_counts (he : N = p^n*(s*t)) (hv : v ≤ n)
    (hk : A.card = p^v*s) (h : TilesWith N A D) : D.card = p^(n-v)*t := by
  apply Nat.eq_of_mul_eq_mul_left (card_pos.mpr h.1)
  rw [h.card,hk,he]
  calc
    _ = p^v * p^(n-v) * (s*t) := by rw [← pow_add,Nat.add_sub_of_le hv]
    _ = _ := by ac_rfl

theorem valuation_mul_pow (hp : p.Prime) (hm : p.Coprime m) (hm' : m ≠ 0) (n : ℕ) :
    padicValNat p (p^n*m) = n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul (pow_pos hp.pos _).ne' hm', padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hm), add_zero]

theorem tile_to_spectral_core (hp : p.Prime) (he : N = p^n*(s*t))
    (hv : v ≤ n) (hst : s.Coprime t) (hm : p.Coprime (s*t))
    (hk : A.card = p^v*s) (h : Tiles N A) : IsSpectral N A := by
  obtain ⟨D,h⟩ := h
  have hmpos : 0 < s*t := Nat.pos_of_mul_pos_left (he ▸ NeZero.pos N : 0 < p^n*(s*t))
  have hs := Nat.pos_of_mul_pos_right hmpos
  have ht := Nat.pos_of_mul_pos_left hmpos
  have hd := tile_counts he hv hk h
  obtain ⟨hps,hpt⟩ := Nat.coprime_mul_iff_right.mp hm
  have hcop : s.Coprime D.card := by
    rw [hd,Nat.coprime_mul_iff_right]
    exact ⟨hps.symm.pow_right _,hst⟩
  let J := pureZeroLevels N p n D
  have hj : J.card = n-v := by
    have hh : padicValNat p N = n := he.symm ▸ valuation_mul_pow hp hm hmpos.ne' n
    rw [show J = _ from rfl, h.symm.pure_card hp ⟨s*t,he⟩ hh,hd,valuation_mul_pow hp hpt ht.ne']
  let b := fun z : digitSet p n J × Fin s => freq N p n t z.1 z.2
  have hi : Function.Injective b := freq_injective he J
  apply spectral_of_family h.1 b _ hi
  · intro x y hne
    have hb := h.vanish_dilate hs hcop _ (sub_ne_zero.mpr (hi.ne hne))
    apply hb.resolve_right
    dsimp only [b]
    rw [smul_sub, freq_scale he, freq_scale he, ← smul_sub]
    exact nonzero_at_digit_diff hp (by rw [he,mul_comm]) h.2.1 x.1.property y.1.property
  · simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      digitSet_card hp.pos (show J ⊆ Icc 1 n from pureZeroLevels_subset ..),hj,
      show n - (n-v) = v by omega, hk]

theorem theoremB_tile_to_spectral (hp : p.Prime) (hv : v ≤ n)
    (hst : s.Coprime t) (hm : p.Coprime (s*t)) [NeZero (p^n*s*t)]
    {A : Finset (ZMod (p^n*s*t))} (hk : A.card = p^v*s)
    (h : Tiles (p^n*s*t) A) : IsSpectral (p^n*s*t) A :=
  tile_to_spectral_core hp (mul_assoc ..) hv hst hm hk h

omit [NeZero N] in
theorem split_card_of_dvd {k : ℕ} (hp : p.Prime) (he : N = p^n*m)
    (hk : k ∣ N) (hk' : 0 < k) : ∃ v ≤ n, k = p^v * Nat.gcd k m := by
  let s := Nat.gcd k m
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hk'
  have ha : s ∣ k := Nat.gcd_dvd_left ..
  have hb : s ∣ m := Nat.gcd_dvd_right ..
  have hc : (k/s).Coprime (m/s) := Nat.coprime_div_gcd_div_gcd hs
  have hd : k/s ∣ p^n * (m/s) := by
    apply Nat.dvd_of_mul_dvd_mul_left hs
    rw [Nat.mul_div_cancel' ha, mul_left_comm, Nat.mul_div_cancel' hb, ← he]
    exact hk
  obtain ⟨v,hv,heq⟩ := (Nat.dvd_prime_pow hp).mp (hc.dvd_of_dvd_mul_right hd)
  exact ⟨v,hv,by rw [← heq,Nat.div_mul_cancel ha]⟩

theorem theoremA_tile_to_spectral (hp : p.Prime) (hm : Squarefree m) (hcop : p.Coprime m)
    [NeZero (p^n*m)] {A : Finset (ZMod (p^n*m))}
    (h : Tiles (p^n*m) A) : IsSpectral (p^n*m) A := by
  obtain ⟨D,h⟩ := h
  let s := Nat.gcd A.card m
  have hs : s * (m/s) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨v,hv,hk⟩ := split_card_of_dvd hp (n := n) (m := m) rfl ⟨D.card,h.card.symm⟩
    (card_pos.mpr h.1)
  exact tile_to_spectral_core hp (t := m/s) (by rw [hs]) hv
    (Nat.coprime_of_squarefree_mul (hs.symm ▸ hm)) (by rw [hs]; exact hcop) hk ⟨D,h⟩

end FugledeCyclic
