import FugledeCyclic.ProjectionInduction
import FugledeCyclic.PureTransfer

namespace FugledeCyclic
open Finset
variable {N s a p n m v t : ℕ} [NeZero N] [NeZero s] {A B : Finset (ZMod N)}

theorem projected_character [NeZero (p^n*s)] (he : N = p^n*s*t)
    (b x : ZMod N) :
    charPair N b ((s*t) • x) * charPair s (red s b) (red s x) =
      charPair (p^n*s) (red (p^n*s) b) ((s+p^n) • red (p^n*s) x) := by
  have hd : p^n*s ∣ N := ⟨_,he⟩
  have h₁ : charPair N b ((s*t) • x) =
      charPair (p^n*s) (red (p^n*s) b) (s • red (p^n*s) x) := by
    rw [mul_comm s t,mul_smul,charPair_red (he.trans (mul_comm ..)),red_smul hd]
  rw [h₁,add_smul,charPair_add,charPair_red (show p^n*s = p^n*s from rfl),
    red_red (dvd_mul_left ..),red_red (dvd_mul_left ..)]

theorem pairRows_orth [NeZero (p^n*s)] (he : N = p^n*s*t)
    (hc : p.Coprime s) (hi : Set.InjOn (red (N := N) (p^n*s)) ↑B)
    (h : PairRows N (s*t) s A B) : OrthRed (p^n*s) B A := by
  intro x hx y hy hne
  have hd : p^n*s ∣ N := ⟨_,he⟩
  have hh := h x hx y hy hne
  simp only [projected_character he,red_sub hd] at hh
  have hu : (s+p^n).Coprime (p^n*s) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_add_self_left,Nat.coprime_self_add_left]
    exact ⟨(hc.pow_left n).symm,hc.pow_left n⟩
  let z := red (p^n*s) x - red (p^n*s) y
  have hz : ∑ b ∈ B.image (red (p^n*s)), charPair (p^n*s) b ((s+p^n) • z) = 0 := by
    rw [sum_image hi]; exact hh
  rwa [charSum_zero_iff,addOrderOf_nsmul,
    (hu.symm.of_dvd_left (order_dvd_N z)).gcd_eq_one,Nat.div_one,← charSum_zero_iff,
    sum_image hi] at hz

theorem project_even_power (hp : p.Prime) (hp2 : 2 < p)
    (he : N = p^n*s*2^a) (hm : p.Coprime (s*2^a)) (hs : ¬2 ∣ s)
    (ha : 0 < a) (hlt : 2^a < p) (hk : A.card = p^v*s) (h : IsSpectralPair N A B)
    [NeZero (p^n*s)] : Projects (p^n*s) A B := by
  have he' : N = (s*2^a)*p^n := by rw [he]; ac_rfl
  obtain ⟨hps,hpe⟩ := Nat.coprime_mul_iff_right.mp hm
  have hse := (Nat.prime_two.coprime_iff_not_dvd.mpr hs).symm.pow_right a
  have hc := (hpe.pow_left n).mul_left hse
  have hk' : (2^a).Coprime A.card := by rw [hk]; exact ((hpe.pow_left v).mul_left hse).symm
  have hi := h.inj_coprime he hc hk'
  have hi' := h.symm.inj_coprime he hc (h.2.1 ▸ hk')
  exact Projects.of_orth h
    (pairRows_orth he hps hi (pairRows hp hp2 he' hm rfl hs ha hlt (h.2.1.symm.trans hk) h.symm))
    (pairRows_orth he hps hi' (pairRows hp hp2 he' hm rfl hs ha hlt hk h))

omit [NeZero s] in
theorem theoremB_projection (hp : p.Prime) (_hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s*t)) (hlt : 2^padicValNat 2 t < p)
    [NeZero (p^n*s*t)] [NeZero (p^n*s)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    Projects (p^n*s) A B := by
  by_cases ho : 2 ∣ t
  · have : NeZero s := ⟨by omega⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let a := padicValNat 2 t
    have ha : 0 < a := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1)
      (by omega : t ≠ 0)).mp (by simpa using ho)
    have hpos : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hp2 := lt_of_le_of_lt hpos hlt
    have hs' := Nat.prime_two.coprime_iff_not_dvd.mp (hst.symm.of_dvd_left ho)
    obtain ⟨hps,hpt⟩ := Nat.coprime_mul_iff_right.mp hm
    have hc := (hpt.pow_left n).mul_left hst
    have hk' : t.Coprime A.card := by rw [hk]; exact ((hpt.pow_left v).mul_left hst).symm
    have hh := project_odd_part (show p^n*s*t = p^n*s*t from rfl) hc hk' h
    exact hh.trans (dvd_mul_right ..) (project_even_power hp hp2 rfl
      (hps.mul_right (hpt.of_dvd_right pow_padicValNat_dvd)) hs' ha hlt
      ((card_image_of_injOn hh.1).trans hk) hh.2.2)
  · exact theoremB_projection_odd hm hst ho hk h

end FugledeCyclic
