import FugledeCyclic.LiftSpectrum

namespace FugledeCyclic
open Finset
variable {N G m p q n a : ℕ} [NeZero N] [NeZero G] {A : Finset (ZMod N)}

/-- Remove the two components of a square-free cofactor by dilation, applying
a common spectrum theorem only in the core. -/
theorem squarefree_extension (he : N = G*m) (hm : Squarefree m) (hc : G.Coprime m)
    (hu : ∀ D : Finset (ZMod G), CommonSpectrum D) (h : Tiles N A) : IsSpectral N A := by
  obtain ⟨D,h⟩ := h
  let s := Nat.gcd A.card m
  let t := m/s
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ (card_pos.mpr h.1)
  have he' : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ht : t.Coprime A.card := by
    simpa [t,s,Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hm (card_pos.mpr h.1).ne'
  let M := s*G
  have : NeZero M := ⟨(Nat.mul_pos hs (NeZero.pos _)).ne'⟩
  have hn : N = t*M := by rw [he,← he']; unfold M; ac_rfl
  obtain ⟨hi,hf⟩ := h.shrink hn ht
  apply spectral_lift hn hi
  have h₀ := hf 0
  have hd : (lower M t 0 D).card ∣ G := by
    obtain ⟨k,hk⟩ := (show s ∣ A.card from Nat.gcd_dvd_left ..)
    have hcard := h₀.card
    rw [card_image_of_injOn hi,hk,mul_assoc] at hcard
    exact ⟨k,by rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left hs hcard).symm⟩
  have hsc : s.Coprime G := hc.symm.of_dvd_left (Nat.gcd_dvd_right ..)
  exact spectral_from_core (show M = s*G from rfl) h₀ (hsc.of_dvd_right hd) (hu _)

/-- The reverse direction of C does not use either prime-size inequality.
Both prime powers may also have exponent zero. -/
theorem theoremC_tile_to_spectral (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : Squarefree m) (hcop : (p*q).Coprime m)
    [NeZero (p^n*q^a*m)] {A : Finset (ZMod (p^n*q^a*m))}
    (h : Tiles (p^n*q^a*m) A) : IsSpectral (p^n*q^a*m) A := by
  obtain ⟨hpm,hqm⟩ := Nat.coprime_mul_iff_left.mp hcop
  have : NeZero (p^n*q^a) := ⟨(Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne'⟩
  exact squarefree_extension rfl hm ((hpm.pow_left n).mul_left (hqm.pow_left a))
    (two_prime_spectrum hp hq hpq rfl) h

end FugledeCyclic
