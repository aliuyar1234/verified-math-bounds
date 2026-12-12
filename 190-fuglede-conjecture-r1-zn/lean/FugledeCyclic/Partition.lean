import FugledeCyclic.Cyclotomic
import FugledeCyclic.Tiling

namespace FugledeCyclic
open Finset
variable {N p n : ℕ} [NeZero N] {A D : Finset (ZMod N)}

theorem TilesWith.vanish (h : TilesWith N A D) (y : ZMod N) (hy : y ≠ 0) :
    (∑ x ∈ A, charPair N x y) = 0 ∨ (∑ x ∈ D, charPair N x y) = 0 := by
  apply mul_eq_zero.mp
  rw [← charPair_sum y hy, ← Fintype.sum_equiv (Equiv.ofBijective _ h.bijective)
    (fun z => charPair N (sumMap A D z) y) (fun x => charPair N x y) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, ← sum_coe_sort A, ← sum_coe_sort D, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [sumMap, charPair_std, add_mul, AddChar.map_add_eq_mul]

theorem TilesWith.cover (h : TilesWith N A D) (hp : p.Prime) (hn : p^n ∣ N) :
    pureZeroLevels N p n A ∪ pureZeroLevels N p n D = Icc 1 n := by
  apply Subset.antisymm (union_subset (pureZeroLevels_subset ..) (pureZeroLevels_subset ..))
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hd := order_div ((pow_dvd_pow p hu).trans hn)
  have he : (↑(N / p^i) : ZMod N) ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at hd
    exact (one_lt_pow₀ hp.one_lt (by omega : i ≠ 0)).ne hd
  rw [mem_union, pureZero_iff hn hi hd, pureZero_iff hn hi hd]
  exact h.vanish _ he

theorem TilesWith.pure_card (h : TilesWith N A D) (hp : p.Prime)
    (hn : p ^ n ∣ N) (hv : padicValNat p N = n) :
    (pureZeroLevels N p n A).card = padicValNat p A.card := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := card_union_le (pureZeroLevels N p n A) (pureZeroLevels N p n D)
  rw [h.cover hp hn, Nat.card_Icc] at ht
  have ha := pureZeroLevels_card_le hp hn h.1
  have hd := pureZeroLevels_card_le hp hn h.2.1
  have he := padicValNat.mul (p := p) (card_pos.mpr h.1).ne' (card_pos.mpr h.2.1).ne'
  rw [h.card, hv] at he
  omega

theorem TilesWith.partition (h : TilesWith N A D) (hp : p.Prime)
    (hn : p ^ n ∣ N) (hv : padicValNat p N = n) :
    pureZeroLevels N p n A = Icc 1 n \ pureZeroLevels N p n D := by
  have : Fact p.Prime := ⟨hp⟩
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
    rw [← h.cover hp hn, mem_union] at h₁
    exact h₁.resolve_right h₂
  rw [card_sdiff_of_subset (pureZeroLevels_subset ..), Nat.card_Icc,
    h.pure_card hp hn hv, h.symm.pure_card hp hn hv]
  have he := padicValNat.mul (p := p) (card_pos.mpr h.1).ne' (card_pos.mpr h.2.1).ne'
  rw [h.card,hv] at he
  omega

end FugledeCyclic
