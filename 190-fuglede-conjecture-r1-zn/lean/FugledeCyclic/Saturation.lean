import FugledeCyclic.Complement

namespace FugledeCyclic
open Finset
variable {N p n m : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem IsSpectralPair.saturated_size (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*m) (hm : p.Coprime m) (hk : m ∣ A.card) :
    A.card = p^(pureZeroLevels N p n B).card*m := by
  apply le_antisymm (h.fiberBound hp he hm)
  apply Nat.le_of_dvd (card_pos.mpr h.1)
  apply (hm.pow_left _).mul_dvd_of_dvd_of_dvd _ hk
  rw [h.2.1]
  exact pureZeroLevels_dvd hp ⟨m,he⟩ B

theorem IsSpectralPair.saturated_dvd (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*m) (hm : p.Coprime m) (hk : m ∣ A.card) :
    A.card ∣ N := by
  have hc : (pureZeroLevels N p n B).card ≤ n := by
    simpa [Nat.card_Icc] using card_le_card (pureZeroLevels_subset p n B)
  rw [h.saturated_size hp he hm hk]
  exact dvd_trans (Nat.mul_dvd_mul (pow_dvd_pow p hc) (dvd_refl m)) (dvd_of_eq he.symm)

theorem IsSpectralPair.saturated_tiles (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*m) (hm : p.Coprime m) (hk : m ∣ A.card) :
    TilesWith N A (coreComplement N p n m (pureZeroLevels N p n B)) := by
  apply Separated.tiles (t := 1) hp (by simpa using he) (by simpa using hm)
    (pureZeroLevels_subset ..) (h.saturated_size hp he hm hk)
  exact h.separated hp he hm

theorem theoremA_common_complement_saturated (hp : p.Prime) (hm : p.Coprime m)
    [NeZero (p^n*m)] {A B : Finset (ZMod (p^n*m))}
    (hk : m ∣ A.card) (h : IsSpectralPair (p^n*m) A B) :
    TilesWith (p^n*m) A (commonComplementA p n m B) := by
  have hh : Nat.gcd B.card m = m := Nat.gcd_eq_right (h.2.1 ▸ hk)
  unfold commonComplementA
  rw [hh]
  exact h.saturated_tiles hp rfl hm hk

theorem theoremB_common_complement_no_unused (hp : p.Prime) (hm : p.Coprime m)
    [NeZero (p^n*m*1)] {A B : Finset (ZMod (p^n*m*1))}
    (hk : m ∣ A.card) (h : IsSpectralPair (p^n*m*1) A B) :
    TilesWith (p^n*m*1) A (commonComplementB p n m 1 B) :=
  h.saturated_tiles hp (mul_one _) hm hk

end FugledeCyclic
