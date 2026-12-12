import FugledeCyclic.Orders
import FugledeCyclic.Tiling

namespace FugledeCyclic
open Finset
variable {N p n s t : ℕ} [NeZero N] {A B : Finset (ZMod N)} {J : Finset ℕ}

def coreComplement (N p n s : ℕ) [NeZero N] (J : Finset ℕ) : Finset (ZMod N) :=
  univ.filter fun z => z.val % p^n ∈ digitSet p n J ∧ s ∣ z.val

theorem mem_core {z : ZMod N} : z ∈ coreComplement N p n s J ↔
    z.val % p^n ∈ digitSet p n J ∧ s ∣ z.val := by simp [coreComplement]

theorem core_card (hp : p.Prime) (he : N = p^n * (s*t)) (hm : p.Coprime (s*t))
    (hJ : J ⊆ Icc 1 n) :
    (coreComplement N p n s J).card = p^(n-J.card)*t := by
  have hmpos : 0 < s*t := Nat.pos_of_mul_pos_left (he ▸ NeZero.pos N : 0 < p^n * (s*t))
  have hs := Nat.pos_of_mul_pos_right hmpos
  have hc := hm.pow_left n
  let D := coreComplement N p n s J
  let f : D → digitSet p n J × Fin t := fun z =>
    (⟨z.val.val % p^n,(mem_core.mp z.property).1⟩,
      ⟨z.val.val % (s*t) / s, (Nat.div_lt_iff_lt_mul hs).mpr
        (by rw [mul_comm t s]; exact Nat.mod_lt _ hmpos)⟩)
  have hi : Function.Injective f := by
    intro x y heq
    have hl : x.val.val ≡ y.val.val [MOD p^n] :=
      congrArg Subtype.val (congrArg Prod.fst heq)
    have hr : x.val.val % (s*t) / s = y.val.val % (s*t) / s :=
      congrArg Fin.val (congrArg Prod.snd heq)
    have hdiv (z : D) : s ∣ z.val.val % (s*t) :=
      Nat.dvd_mod_iff (dvd_mul_right s t) |>.mpr (mem_core.mp z.property).2
    have hr' : x.val.val ≡ y.val.val [MOD s*t] := by
      have hh := congrArg (s * ·) hr
      rwa [Nat.mul_div_cancel' (hdiv x), Nat.mul_div_cancel' (hdiv y)] at hh
    have hxy := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hl,hr'⟩
    rw [← he, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at hxy
    exact Subtype.ext hxy
  have hu : Function.Surjective f := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let r := Nat.chineseRemainder hc a (s*b)
    have hlt : r.val < N := by
      rw [he]
      exact Nat.chineseRemainder_lt_mul hc _ _ (pow_pos hp.pos _).ne' hmpos.ne'
    have hz : (r.val : ZMod N).val = r.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
    have ha' : r.val % p^n = a :=
      Eq.trans r.property.1 (Nat.mod_eq_of_lt (mem_digitSet.mp ha).1)
    have hb' : r.val % (s*t) = s*b :=
      Eq.trans r.property.2 (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hb hs))
    have hd : (r.val : ZMod N) ∈ D := by
      rw [show D = coreComplement N p n s J from rfl, mem_core,hz,ha']
      refine ⟨ha, (Nat.dvd_mod_iff (dvd_mul_right s t)).mp ?_⟩
      rw [hb']
      exact dvd_mul_right _ _
    refine ⟨⟨_,hd⟩, Prod.ext (Subtype.ext ?_) (Fin.ext ?_)⟩
    · exact (congrArg (· % p^n) hz).trans ha'
    · change (r.val : ZMod N).val % (s*t) / s = b
      rw [hz,hb',Nat.mul_div_cancel_left _ hs]
  simpa [D, digitSet_card hp.pos hJ] using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)

/-- The difference exclusion needed for lifting a common complement. -/
def Separated (p n s : ℕ) (J : Finset ℕ) (A : Finset (ZMod N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x.val ≡ y.val [MOD s] →
    ∃ j ∈ J, x.val ≡ y.val [MOD p^(n-j)] ∧ dig p n j x.val ≠ dig p n j y.val

theorem IsSpectralPair.separated (h : IsSpectralPair N A B)
    (hp : p.Prime) (he : N = p^n*s) (hm : p.Coprime s) :
    Separated p n s (pureZeroLevels N p n B) A := by
  intro x hx y hy hne hxy
  obtain ⟨j,hj,ho⟩ := h.sameFiber hp he hx hy hne hxy
  have hh := pureZeroLevels_subset p n B hj
  refine ⟨j,hj,?_,diff_digit hp he hm hh ho⟩
  have hn := (mem_Icc.mp hh).2
  have he' : N = p^j * (p^(n-j)*s) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn, he]
  exact ((order_dvd_iff_modEq (pow_pos hp.pos j) he').mp (dvd_of_eq ho)).of_mul_right s

theorem Separated.tiles (hp : p.Prime) (he : N = p^n*(s*t)) (hm : p.Coprime (s*t))
    (hJ : J ⊆ Icc 1 n) (hk : A.card = p^J.card*s) (h : Separated p n s J A) :
    TilesWith N A (coreComplement N p n s J) := by
  apply tilesWith_of_card_inj
  · have hc : J.card ≤ n := by simpa [Nat.card_Icc] using card_le_card hJ
    rw [core_card hp he hm hJ,hk,he]
    calc
      _ = p^J.card * p^(n-J.card) * (s*t) := by ac_rfl
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hc]
  intro a ha b hb d hd e he' hab
  by_contra hne
  have hsum : a.val + d.val ≡ b.val + e.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simpa using hab
  have hd' := mem_core.mp hd
  have he'' := mem_core.mp he'
  have hde : d.val ≡ e.val [MOD s] :=
    (Nat.modEq_zero_iff_dvd.mpr hd'.2).trans (Nat.modEq_zero_iff_dvd.mpr he''.2).symm
  have hs : s ∣ N := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  obtain ⟨j,hj,hl,hne'⟩ := h a ha b hb hne (hde.add_right_cancel (hsum.of_dvd hs))
  have hj' := hJ hj
  have ht : p^(n-j+1) ∣ N := by
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj'; omega)) _
  have ht' := hsum.of_dvd ht
  have hh := hl.add_left_cancel (ht'.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))
  have heq : dig p n j d.val = dig p n j e.val := by
    rw [← dig_mod hj' p d.val, ← dig_mod hj' p e.val,
      (mem_digitSet.mp hd'.1).2 j hj, (mem_digitSet.mp he''.1).2 j hj]
  have hf := (modEq_step hh heq).add_right_cancel ht'
  apply hne'
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b.val, ← pow_succ]
  exact congrArg (· / p^(n-j)) hf

end FugledeCyclic
