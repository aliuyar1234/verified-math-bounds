import FugledeCyclic.Erasure

namespace FugledeCyclic
open Finset
variable {N p n m c v : ℕ} [NeZero N] [NeZero m] {B : Finset (ZMod N)}

/-- Both points can be retained when they do not split at a recorded digit. -/
def Keep (p n : ℕ) (J : Finset ℕ) (x y : ZMod N) : Prop :=
  ∀ j ∈ J, red (p^(n-j)) x = red (p^(n-j)) y →
    red (p^(n-j+1)) x = red (p^(n-j+1)) y

omit [NeZero N] in
theorem not_keep {J : Finset ℕ} {x y : ZMod N} (h : ¬Keep p n J x y) :
    ∃ j ∈ J, x.val ≡ y.val [MOD p^(n-j)] ∧ dig p n j x.val ≠ dig p n j y.val := by
  unfold Keep at h
  push Not at h
  obtain ⟨j,hj,he,hn⟩ := h
  have hh := (red_eq_iff ..).mp he
  exact ⟨j,hj,hh,fun hd => hn ((red_eq_iff ..).mpr (modEq_step hh hd))⟩

omit [NeZero m] in
theorem level_count_small {A B : Finset (ZMod N)} (hp : p.Prime)
    (he : N = m*p^n) (hm : p.Coprime m) (hc : p.Coprime c)
    (hb : m < p*c) (hk : B.card = p^v*c) (h : IsSpectralPair N A B) :
    (pureZeroLevels N p n B).card = v := by
  have hc' := right_ne_zero_of_mul (hk ▸ (card_pos.mpr h.symm.1).ne' : p^v*c ≠ 0)
  have hn : p^n ∣ N := by rw [he]; exact dvd_mul_left ..
  have hl := pureZeroLevels_card_le hp hn h.symm.1
  rw [hk,valuation_mul_pow hp hc hc'] at hl
  apply le_antisymm hl
  by_contra! hlt
  have hh := h.fiberBound hp (he.trans (mul_comm ..)) hm
  rw [h.2.1,hk] at hh
  have hg := Nat.mul_le_mul_right c (Nat.pow_le_pow_right hp.pos
    (show (pureZeroLevels N p n B).card+1 ≤ v from hlt))
  rw [pow_succ,mul_assoc] at hg
  exact (Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos _)).not_ge (hg.trans hh)

omit [NeZero N] in
theorem last_exists {j : ℕ} (hj : (pureZeroLevels N p n B).card = j+1) :
    ∃ r, LastLevel N p n (r+1) B := by
  let J := pureZeroLevels N p n B
  have hh : J.Nonempty := card_pos.mp (by unfold J; omega)
  have hmax := J.max'_mem hh
  have hle := (mem_Icc.mp (pureZeroLevels_subset p n B hmax)).1
  refine ⟨J.max' hh - 1,?_⟩
  rw [Nat.sub_add_cancel hle]
  exact ⟨hmax,fun i hi => J.le_max' i hi⟩

theorem transfer (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m) (hc : p.Coprime c)
    (hb : m < p*c) (hk : B.card = p^v*c)
    (hv : (pureZeroLevels N p n B).card = v) :
    ∃ B₀ : Finset (ZMod m), ∀ A, IsSpectralPair N A B →
      ∀ x ∈ A, ∀ y ∈ A, Keep p n (pureZeroLevels N p n B) x y →
        ∃ A₀, IsSpectralPair m A₀ B₀ ∧ A₀.card = c ∧
          red m x ∈ A₀ ∧ red m y ∈ A₀ ∧ (red m x = red m y → x = y) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcp : c ≠ 0 := (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hb)).ne'
  induction v generalizing B with
  | zero =>
    rw [pow_zero,one_mul] at hk
    refine ⟨B.image (red m),fun A h x hx y hy _ => ?_⟩
    have hn : ¬2 ∣ p^n := fun hd => by
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)
      omega
    have hh := project_odd he (hm.symm.pow_right n) hn
      (by rw [h.2.1,hk]; exact hc.pow_left _) h
    exact ⟨_,hh.2.2,by rw [card_image_of_injOn hh.1,h.2.1,hk],mem_image_of_mem _ hx,
      mem_image_of_mem _ hy,fun eq => hh.1 hx hy eq⟩
  | succ v ih =>
    obtain ⟨j,hj⟩ := last_exists hv
    let g : ZMod (p^j) → ZMod p := fun _ => 0
    have hk' : (layer B p j g).card = p^v*c := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [layer_card hp he hm hj.1 g,hk,pow_succ',mul_assoc]
    have hn : (layer B p j g).Nonempty := card_pos.mp (by rw [hk']; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hcp))
    have hj' := erased_levels hp he hm hj hc hv g hk' hn
    obtain ⟨B₀,hh⟩ := ih hk' (by rw [hj',card_erase_of_mem hj.1,hv,Nat.add_sub_cancel])
    refine ⟨B₀,fun A h x hx y hy hkeep => ?_⟩
    obtain ⟨f,hx',hy'⟩ := choose_layer hx hy (hkeep _ hj.1)
    have hval : (pureZeroLevels N p n B).card = padicValNat p B.card := by
      rw [hv,hk,valuation_mul_pow hp hc hcp]
    have hbound : p^((pureZeroLevels N p n B).card-1)*m < A.card := by
      rw [hv,Nat.add_sub_cancel,h.2.1,hk,pow_succ,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos _)
    have hh' := erasure hp hp2 he hm h hj hval hbound f g
    apply hh _ hh' _ hx' _ hy'
    rw [hj']
    exact fun i hi => hkeep i (mem_of_mem_erase hi)

end FugledeCyclic
