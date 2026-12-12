import FugledeCyclic.ShapeSmall
import FugledeCyclic.TheoremC

namespace FugledeCyclic
open Finset
variable {N p n q a m v c s e t : ℕ} [NeZero N] {A B : Finset (ZMod N)}

theorem small_gap (hq : q.Prime) (ha : 1 ≤ a) (hqm : q.Coprime m)
    (hs : 0 < s) (hcp : 0 < c) (hsc : s ∣ c) (hsm : s ∣ m) (he : e ∣ 2) (hem : e ∣ m)
    (hqc : q ≠ 2 → q ∣ c)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q^(a-1) < p) (htwo : q = 2 → 2^a < p) :
    q^a * (s*e) < p*c := by
  by_cases h : q = 2
  · have he1 : e = 1 := by
      have hh := Nat.dvd_gcd he hem
      rw [← h,hqm.gcd_eq_one] at hh
      exact Nat.eq_one_of_dvd_one hh
    rw [he1,mul_one,h]
    exact (Nat.mul_lt_mul_of_pos_right (htwo h) hs).trans_le
      (Nat.mul_le_mul_left p (Nat.le_of_dvd hcp hsc))
  · have hqs := hqm.of_dvd_right hsm
    have hh := hqs.mul_dvd_of_dvd_of_dvd (hqc h) hsc
    have hle : e ≤ Nat.gcd 2 m := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by decide)) (Nat.dvd_gcd he hem)
    have hlt := (Nat.mul_le_mul_right (q^(a-1)) hle).trans_lt (hodd h)
    calc
      _ = e*q^(a-1)*(q*s) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel ha,pow_succ]
        ac_rfl
      _ < p*(q*s) := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hq.pos hs)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hh)

theorem shapeC (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (he : N = p^n*q^a*m) (hm : Squarefree m) (hcop : (p*q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q^(a-1) < p) (htwo : q = 2 → 2^a < p)
    (h : IsSpectralPair N A B) : Shape p n q a (Nat.gcd A.card m) A B := by
  obtain ⟨hpm,hqm⟩ := Nat.coprime_mul_iff_left.mp hcop
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  by_cases hqk : q ≠ 2 ∧ ¬q ∣ A.card
  · have hq2 := lt_of_le_of_ne hq.two_le (Ne.symm hqk.1)
    have he' : N = q^a*(p^n*m) := by rw [he]; ac_rfl
    exact (Shape.drop_left hq hq2 hp he' hm ((hc.symm.pow_right _).mul_right hqm)
      hpm hqk.2 h).swap
  have hpos := card_pos.mpr h.1
  obtain ⟨e,t,heq,he2,ho,hkt⟩ := split_squarefree hm hpos.ne'
  let s := Nat.gcd A.card m
  let c := A.card.divMaxPow p
  let v := padicValNat p A.card
  let M := p^n*(q^a*(s*e))
  have hk : p^v*c = A.card := Nat.pow_padicValNat_mul_divMaxPow ..
  have hcp : 0 < c := Nat.pos_of_mul_pos_left (hk.symm ▸ hpos : 0 < p^v*c)
  have hc' : p.Coprime c := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hp.one_lt hpos.ne')
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hpos
  have hsm : s ∣ m := Nat.gcd_dvd_right ..
  have hsc : s ∣ c := by
    apply ((hpm.of_dvd_right hsm).symm.pow_right v).dvd_of_dvd_mul_left
    rw [hk]; exact Nat.gcd_dvd_left ..
  have hqc (hne : q ≠ 2) : q ∣ c := by
    apply (hc.symm.pow_right v).dvd_of_dvd_mul_left
    rw [hk]; exact of_not_not fun hn => hqk ⟨hne,hn⟩
  have heq' : m = (s*e)*t := heq
  have hme : s*e ∣ m := ⟨t,heq'⟩
  have hem := (dvd_mul_left e s).trans hme
  have hb := small_gap hq ha hqm hs hcp hsc hsm he2 hem hqc hodd htwo
  have hmf : Squarefree (s*e*t) := heq' ▸ hm
  have hst := Nat.coprime_of_squarefree_mul hmf
  have hsf := ((Nat.squarefree_mul hst).mp hmf).1
  have hem' : t ∣ m := by rw [heq']; exact dvd_mul_left ..
  have hN : N = M*t := by
    unfold M
    rw [he]; conv_lhs => rhs; rw [heq']
    ac_rfl
  have : NeZero M := ⟨left_ne_zero_of_mul (hN ▸ NeZero.ne N : M*t ≠ 0)⟩
  have hmc : M.Coprime t := ((hpm.of_dvd_right hem').pow_left n).mul_left
    (((hqm.of_dvd_right hem').pow_left a).mul_left hst)
  have hh := project_odd hN hmc ho (Nat.coprime_mul_iff_left.mp hkt).2 h
  have hpc := (hc.pow_right a).mul_right (hpm.of_dvd_right hme)
  have hsmall := shape_small hp hp2 hq hpq (show M = p^n*(q^a*(s*e)) from rfl)
    hsf hpc (hqm.of_dvd_right hme) hc' hb (by rw [card_image_of_injOn hh.1,hk]) hh.2.2
  have hec := (Nat.coprime_mul_iff_left.mp hkt).1.of_dvd_right
    (show c ∣ A.card from ⟨p^v,by rw [mul_comm,hk]⟩)
  have hg : Nat.gcd c (s*e) = s := by
    rw [Nat.gcd_comm,mul_comm s e,Nat.gcd_mul_of_coprime_of_dvd hec hsc]
  rw [hg] at hsmall
  exact hsmall.lift (hN.trans (mul_comm ..)) (dvd_mul_right ..)
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _) hh

theorem theoremC_common_complement (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpodd : Odd p) (_hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m)
    (hcop : (p*q).Coprime m) (hodd : q ≠ 2 → Nat.gcd 2 m * q^(a-1) < p)
    (htwo : q = 2 → 2^a < p) [NeZero (p^n*q^a*m)] (B A : Finset (ZMod (p^n*q^a*m)))
    (h : IsSpectralPair (p^n*q^a*m) A B) :
    TilesWith (p^n*q^a*m) A (commonComplementC p n q a m B) := by
  have hp2 := lt_of_le_of_ne hp.two_le (by rintro rfl; obtain ⟨k,hk⟩ := hpodd; omega)
  have hh := shapeC hp hp2 hq hpq ha rfl hm hcop hodd htwo h
  have hg : Nat.gcd A.card m = Nat.gcd B.card m := by rw [h.2.1]
  rw [hg] at hh
  let s := Nat.gcd B.card m
  let t := m/s
  have hs : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  obtain ⟨hpm,hqm⟩ := Nat.coprime_mul_iff_left.mp hcop
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  exact hh.tiles hp hq (t := t) (by rw [hs,mul_assoc]) (by rw [hs]; exact (hc.pow_right _).mul_right hpm) (by rw [hs]; exact hqm)

theorem theoremC (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpodd : Odd p)
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hm : Squarefree m) (hcop : (p*q).Coprime m)
    (hodd : q ≠ 2 → Nat.gcd 2 m * q^(a-1) < p) (htwo : q = 2 → 2^a < p)
    [NeZero (p^n*q^a*m)] (A : Finset (ZMod (p^n*q^a*m))) (_ha : A.Nonempty) :
    IsSpectral (p^n*q^a*m) A ↔ Tiles (p^n*q^a*m) A := by
  refine ⟨?_,theoremC_tile_to_spectral hp hq hpq hm hcop⟩
  rintro ⟨B,h⟩
  exact ⟨_,theoremC_common_complement hp hq hpq hpodd hn ha hm hcop hodd htwo B A h⟩

end FugledeCyclic
