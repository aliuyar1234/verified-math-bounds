import FugledeCyclic.ShapeBase
import FugledeCyclic.OtherLevels

namespace FugledeCyclic
open Finset
variable {N p n q a m v c : ℕ} [NeZero N] {A B : Finset (ZMod N)}

/-- Transfer through the p digits. All choices of column children can use
one fixed row selection, so their pure q lists agree by tiling partition. -/
theorem shape_small (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime) (hpq : p ≠ q)
    (he : N = p^n*(q^a*m)) (hm : Squarefree m) (hpc : p.Coprime (q^a*m))
    (hqc : q.Coprime m) (hc : p.Coprime c)
    (hb : q^a*m < p*c) (hk : A.card = p^v*c) (h : IsSpectralPair N A B) :
    Shape p n q a (Nat.gcd c m) A B := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (q^a*m) := ⟨right_ne_zero_of_mul (he ▸ NeZero.ne N : p^n*(q^a*m) ≠ 0)⟩
  have hc' : c ≠ 0 := (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hb)).ne'
  let s := Nat.gcd c m
  let t := m/s
  have hst : s*t = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he' := he.trans (mul_comm ..)
  have hqd : q^a ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have hqv : padicValNat q N = a := by
    have hh : N = q^a*(p^n*m) := by rw [he]; ac_rfl
    have hne := right_ne_zero_of_mul (hh ▸ NeZero.ne N : q^a*(p^n*m) ≠ 0)
    rw [hh,valuation_mul_pow hq ((((Nat.coprime_primes hp hq).mpr hpq).symm.pow_right n).mul_right hqc) hne]
  induction v generalizing A B with
  | zero =>
    rw [pow_zero,one_mul] at hk
    have hf := Shape.drop_left hp hp2 hq he hm hpc hqc
      (by rw [hk]; exact hp.coprime_iff_not_dvd.mp hc) h
    rwa [hk] at hf
  | succ v ih =>
    have hkB := h.2.1.symm.trans hk
    have hv := level_count_small hp he' hpc hc hb hkB h
    obtain ⟨j,hj⟩ := last_exists hv
    have hval : (pureZeroLevels N p n B).card = padicValNat p B.card := by
      rw [hv,hkB,valuation_mul_pow hp hc hc']
    have hbound : p^((pureZeroLevels N p n B).card-1)*(q^a*m) < A.card := by
      rw [hv,Nat.add_sub_cancel,hk,pow_succ,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos _)
    have hpair := erasure hp hp2 he' hpc h hj hval hbound
    have hks (g) : (layer B p j g).card = p^v*c := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [layer_card hp he' hpc hj.1 g,hkB,pow_succ',mul_assoc]
    let f₀ : ZMod (p^(n-(j+1))) → ZMod p := fun _ => 0
    let g₀ : ZMod (p^j) → ZMod p := fun _ => 0
    let X := layer A p (n-(j+1)) f₀
    let D := prodComp N p n q a s (pureZeroLevels N p n X) (pureZeroLevels N q a X)
    have htile (g) : TilesWith N (layer B p j g) D := by
      have hh := ih (hks g) (hpair f₀ g).symm
      exact hh.tiles hp hq (t := t) (by rw [hst]; exact he)
        (by rw [hst]; exact hpc) (by rw [hst]; exact hqc)
    have hq' := other_levels hp hq hpq he' hpc hj.1 hqd hqv htile g₀
    have hp' := erased_levels hp he' hpc hj hc hv g₀ (hks g₀) (hpair f₀ g₀).symm.1
    have hsm (f) := ih ((hpair f g₀).2.1.trans (hks g₀)) (hpair f g₀)
    constructor
    · have hsmall := (hsm f₀).1
      rw [(hpair f₀ g₀).2.1,hks g₀,hp',card_erase_of_mem hj.1,hv,Nat.add_sub_cancel,hq'] at hsmall
      rw [hk,hv,pow_succ',mul_assoc,hsmall]
      ac_rfl
    · intro x hx y hy hs hx' hy'
      obtain ⟨f,hxf,hyf⟩ := choose_layer hx hy (hx' _ hj.1)
      apply (hsm f).2 _ hxf _ hyf hs
      · rw [hp']
        exact fun i hi => hx' i (mem_of_mem_erase hi)
      · rwa [hq']

end FugledeCyclic
