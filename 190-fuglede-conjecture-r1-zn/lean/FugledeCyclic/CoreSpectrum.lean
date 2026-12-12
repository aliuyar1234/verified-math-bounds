import FugledeCyclic.MixedZeros
import FugledeCyclic.TileToSpec

noncomputable section
namespace FugledeCyclic
open Finset
variable {N P Q p q n a : ℕ} [NeZero N] {D A : Finset (ZMod N)}

def CommonSpectrum (D : Finset (ZMod N)) : Prop :=
  ∃ L, ∀ A, TilesWith N A D → IsSpectralPair N A L

def freeDigits (D : Finset (ZMod N)) (p n : ℕ) :=
  digitSet p n (pureZeroLevels N p n D)

theorem free_count (h : TilesWith N A D) (hp : p.Prime) (he : N = p^n*Q)
    (hc : p.Coprime Q) : (freeDigits D p n).card = p^padicValNat p A.card := by
  have hh : padicValNat p N = n := by
    have hQ := right_ne_zero_of_mul (he ▸ NeZero.ne N : p^n*Q ≠ 0)
    rw [he,valuation_mul_pow hp hc hQ]
  have hn : p^n ∣ N := ⟨Q,he⟩
  have hpart := h.partition hp hn hh
  have ht := h.pure_card hp hn hh
  rw [hpart,card_sdiff_of_subset (pureZeroLevels_subset ..),Nat.card_Icc,
    Nat.add_sub_cancel] at ht
  rw [freeDigits,digitSet_card hp.pos (pureZeroLevels_subset ..),ht]

theorem two_count (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    {k : ℕ} (hk : k ∣ p^n*q^a) :
    p^padicValNat p k * q^padicValNat q k = k := by
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hk
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
  rw [he,valuation_mul_pow hp (hc.pow_right j) (pow_pos hq.pos j).ne']
  have hh : padicValNat q (p^i*q^j) = j := by
    rw [mul_comm,valuation_mul_pow hq (hc.symm.pow_right i) (pow_pos hp.pos i).ne']
  rw [hh]

theorem nonzero_at_red_diff (hp : p.Prime) (he : N = Q*p^n) (hd : D.Nonempty)
    {x y : ZMod N} (hx : (red (p^n) x).val ∈ freeDigits D p n)
    (hy : (red (p^n) y).val ∈ freeDigits D p n) :
    ∑ d ∈ D, charPair N d (Q • (x-y)) ≠ 0 := by
  have : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  have hh := nonzero_at_digit_diff hp he hd hx hy
  rw [smul_sub,← up_red he,← up_red he]
  simpa only [smul_sub,up,nsmul_eq_mul,Nat.cast_mul] using hh

theorem two_prime_spectrum (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : N = p^n*q^a) (D : Finset (ZMod N)) : CommonSpectrum D := by
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  have hPQ := (hc.pow_left n).pow_right a
  have : NeZero (p^n) := ⟨(pow_pos hp.pos _).ne'⟩
  have : NeZero (q^a) := ⟨(pow_pos hq.pos _).ne'⟩
  let L : Finset (ZMod N) := univ.filter fun z =>
    (red (p^n) z).val ∈ freeDigits D p n ∧ (red (q^a) z).val ∈ freeDigits D q a
  have hL (z : ZMod N) : z ∈ L ↔ (red (p^n) z).val ∈ freeDigits D p n ∧
      (red (q^a) z).val ∈ freeDigits D q a := by simp [L]
  let f : L → freeDigits D p n × freeDigits D q a := fun z =>
    (⟨_,(hL z.val |>.mp z.property).1⟩,⟨_,(hL z.val |>.mp z.property).2⟩)
  have hi : Function.Injective f := by
    intro x y heq
    have h₁ : red (p^n) x.val = red (p^n) y.val :=
      ZMod.val_injective _ (congrArg Subtype.val (congrArg Prod.fst heq))
    have h₂ : red (q^a) x.val = red (q^a) y.val :=
      ZMod.val_injective _ (congrArg Subtype.val (congrArg Prod.snd heq))
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hPQ).mp
      ⟨(red_eq_iff ..).mp h₁,(red_eq_iff ..).mp h₂⟩
    rw [← he, ← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh
    exact Subtype.ext hh
  have hs : Function.Surjective f := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    let z := Nat.chineseRemainder hPQ u v
    have h₁ : (red (p^n) (z.val : ZMod N)).val = u := by
      rw [red_cast (show p^n ∣ N from ⟨_,he⟩),ZMod.val_natCast]
      exact Eq.trans z.property.1 (Nat.mod_eq_of_lt (mem_digitSet.mp hu).1)
    have h₂ : (red (q^a) (z.val : ZMod N)).val = v := by
      rw [red_cast (show q^a ∣ N by rw [he]; exact dvd_mul_left ..),ZMod.val_natCast]
      exact Eq.trans z.property.2 (Nat.mod_eq_of_lt (mem_digitSet.mp hv).1)
    have hz : (z.val : ZMod N) ∈ L := (hL _).mpr ⟨h₁.symm ▸ hu,h₂.symm ▸ hv⟩
    exact ⟨⟨_,hz⟩,Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
  refine ⟨L,fun A h => ⟨h.1,?_,?_⟩⟩
  · have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
    simp only [Fintype.card_prod,Fintype.card_coe] at hh
    rw [hh,free_count h hp he (hc.pow_right a),
      free_count h hq (he.trans (mul_comm ..)) (hc.symm.pow_right n)]
    exact (two_count hp hq hc (show A.card ∣ p^n*q^a from ⟨D.card,he.symm.trans h.card.symm⟩)).symm
  · intro x hx y hy hne
    obtain ⟨hx₁,hx₂⟩ := (hL _).mp hx
    obtain ⟨hy₁,hy₂⟩ := (hL _).mp hy
    exact two_prime_mixed hp hq hpq (dvd_of_eq he) _ _ h _ (sub_ne_zero.mpr hne)
      (nonzero_at_red_diff hq he h.2.1 hx₂ hy₂)
      (nonzero_at_red_diff hp (he.trans (mul_comm ..)) h.2.1 hx₁ hy₁)

end FugledeCyclic
