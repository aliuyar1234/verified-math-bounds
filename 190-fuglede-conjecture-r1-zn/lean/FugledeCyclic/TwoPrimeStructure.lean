import FugledeCyclic.LowerTiles

namespace FugledeCyclic
open Finset
variable {N p q n a : ℕ} [NeZero N] {A D : Finset (ZMod N)}

theorem TilesWith.no_unit_differences (h : TilesWith N A D) (hn : 1 < N)
    {x y d e : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hd : d ∈ D) (he : e ∈ D)
    (hu : IsUnit (x-y)) (hv : IsUnit (e-d)) : False := by
  let u := (e-d) * ↑hu.unit⁻¹
  have hunit : IsUnit u := hv.mul (Units.isUnit _)
  have hc : u.val.Coprime N := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hunit)
  have hpos : 0 < u.val := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,Nat.coprime_zero_left] at hc
    omega
  have hac := hc.of_dvd_right (show A.card ∣ N from ⟨D.card,h.card.symm⟩)
  have hb := dilation (fun d : D => d.val) hpos (κ := ↥A) (by simpa using hac)
    (fun z : A => z.val) h.symm.bijective
  have heq : d + u.val • x = e + u.val • y := by
    have hh : u * (x-y) = e-d := by
      unfold u
      rw [mul_assoc, show (↑hu.unit⁻¹ : ZMod N) * (x-y) = 1 from hu.unit.inv_mul, mul_one]
    rw [nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    linear_combination hh
  have hp := hb.1 (a₁ := (⟨d,hd⟩,⟨x,hx⟩)) (a₂ := (⟨e,he⟩,⟨y,hy⟩)) heq
  have hde : d = e := congrArg (fun z : D × A => z.1.val) hp
  have : Fact (1 < N) := ⟨hn⟩
  rw [hde,sub_self] at hv
  exact not_isUnit_zero hv

theorem unit_of_diff (hp : p.Prime) (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N)
    (hN : N ∣ p^n*q^a) {x y : ZMod N}
    (hx : red p x ≠ red p y) (hy : red q x ≠ red q y) : IsUnit (x-y) := by
  have h (r : ℕ) (hr : r.Prime) (hrN : r ∣ N) (hne : red r x ≠ red r y) :
      (x-y).val.Coprime r := by
    apply (hr.coprime_iff_not_dvd.mpr _).symm
    intro hd
    exact hne (sub_eq_zero.mp ((red_sub hrN x y).symm.trans
      ((ZMod.natCast_eq_zero_iff ..).mpr hd)))
  have hc := ((h p hp hpN hx).pow_right n).mul_right ((h q hq hqN hy).pow_right a)
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_iff_coprime _ N).mpr (hc.of_dvd_right hN)

omit [NeZero N] in
theorem fixed_or_cross (p q : ℕ) (ha : A.Nonempty) :
    Fixed p A ∨ Fixed q A ∨ ∃ x ∈ A, ∃ y ∈ A, red p x ≠ red p y ∧ red q x ≠ red q y := by
  obtain ⟨x,hx⟩ := ha
  by_cases hp : ∀ y ∈ A, red p y = red p x
  · exact Or.inl ⟨x,filter_eq_self.mpr hp⟩
  by_cases hq : ∀ y ∈ A, red q y = red q x
  · exact Or.inr (Or.inl ⟨x,filter_eq_self.mpr hq⟩)
  push Not at hp hq
  obtain ⟨y,hy,hyp⟩ := hp
  obtain ⟨z,hz,hzq⟩ := hq
  right; right
  by_cases hyq : red q y = red q x
  · by_cases hzp : red p z = red p x
    · exact ⟨y,hy,z,hz,by rw [hzp]; exact hyp,by rw [hyq]; exact hzq.symm⟩
    · exact ⟨z,hz,x,hx,hzp,hzq⟩
  · exact ⟨y,hy,x,hx,hyp,hyq⟩

theorem TilesWith.two_prime_fixed (h : TilesWith N A D)
    (hp : p.Prime) (hq : q.Prime) (hpN : p ∣ N) (hqN : q ∣ N) (hN : N ∣ p^n*q^a) :
    (Fixed p A ∨ Fixed p D) ∨ (Fixed q A ∨ Fixed q D) := by
  rcases fixed_or_cross p q h.1 with h₁|h₁|⟨x,hx,y,hy,hxp,hxq⟩
  · exact Or.inl (Or.inl h₁)
  · exact Or.inr (Or.inl h₁)
  rcases fixed_or_cross p q h.2.1 with h₂|h₂|⟨e,he,d,hd,hep,heq⟩
  · exact Or.inl (Or.inr h₂)
  · exact Or.inr (Or.inr h₂)
  have hn := hp.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos _) hpN)
  exact (h.no_unit_differences hn hx hy hd he (unit_of_diff hp hq hpN hqN hN hxp hxq)
    (unit_of_diff hp hq hpN hqN hN hep heq)).elim

end FugledeCyclic
