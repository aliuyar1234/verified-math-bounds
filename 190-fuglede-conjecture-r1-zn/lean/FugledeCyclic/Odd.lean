import FugledeCyclic.OddProjection
import FugledeCyclic.ForwardAB

namespace FugledeCyclic
open Finset
variable {N M p n v s t : ℕ} [NeZero N] [NeZero M] {A B : Finset (ZMod N)}

theorem project_odd (he : N = M*t) (hm : M.Coprime t)
    (ho : ¬2 ∣ t) (hk : t.Coprime A.card) (h : IsSpectralPair N A B) : Projects M A B := by
  induction t using Nat.recOnPosPrimePosCoprime generalizing M N with
  | zero => simp at ho
  | one =>
    rw [mul_one] at he
    subst M
    exact Projects.self h
  | prime_pow p n hp hn =>
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (by rintro rfl; exact ho (dvd_pow_self _ hn.ne'))
    exact project_prime_power hp hp2 he ((Nat.coprime_pow_left_iff hn ..).mp hm.symm) hn h
      (hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hn ..).mp hk))
  | coprime a b _ _ hab ha hb =>
    obtain ⟨hac,hbc⟩ := Nat.coprime_mul_iff_right.mp hm
    obtain ⟨hak,hbk⟩ := Nat.coprime_mul_iff_left.mp hk
    have hea : N = M*a*b := by rw [he,mul_assoc]
    have : NeZero (M*a) := ⟨left_ne_zero_of_mul (hea ▸ NeZero.ne N : M*a*b ≠ 0)⟩
    have h₁ := hb hea (hbc.mul_left hab) (fun d => ho (dvd_mul_of_dvd_right d _)) hbk h
    refine h₁.trans (dvd_mul_right ..) (ha rfl hac (fun d => ho (dvd_mul_of_dvd_left d _))
      ?_ h₁.2.2)
    rwa [card_image_of_injOn h₁.1]

theorem theoremB_projection_odd (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] [NeZero (p^n*s)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) : Projects (p^n*s) A B := by
  have hpt := (Nat.coprime_mul_iff_right.mp hcop).2
  exact project_odd rfl ((hpt.pow_left n).mul_left hst) ho
    (by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm) h

theorem theoremB_common_complement_odd (hp : p.Prime) (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    TilesWith (p^n*s*t) A (commonComplementB p n s t B) := by
  have : NeZero (p^n*s) := ⟨left_ne_zero_of_mul (NeZero.ne (p^n*s*t))⟩
  exact (theoremB_projection_odd hcop hst ho hk h).complement hp rfl hcop
    (by rw [hk]; exact dvd_mul_left ..)

theorem theoremB_odd (hp : p.Prime) (hv : v ≤ n) (hcop : p.Coprime (s*t))
    (hst : s.Coprime t) (ho : ¬2 ∣ t)
    [NeZero (p^n*s*t)] {A : Finset (ZMod (p^n*s*t))} (hk : A.card = p^v*s) :
    IsSpectral (p^n*s*t) A ↔ Tiles (p^n*s*t) A := by
  refine ⟨?_,theoremB_tile_to_spectral hp hv hst hcop hk⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremB_common_complement_odd hp hcop hst ho hk h⟩

end FugledeCyclic
