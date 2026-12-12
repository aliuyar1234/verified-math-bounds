import FugledeCyclic.LayerSteps
import FugledeCyclic.PieceRatio

namespace FugledeCyclic
open Finset
variable {N p n m j v c : ℕ} [NeZero N] [NeZero p] [NeZero m] {A B : Finset (ZMod N)}

/-- In the original group the selected rows and columns are already orthogonal.
Keeping the original labels avoids renumbering levels above the erased digit. -/
theorem erasure (hp : p.Prime) (hp2 : 2 < p)
    (he : N = m*p^n) (hm : p.Coprime m)
    (h : IsSpectralPair N A B) (hj : LastLevel N p n (j+1) B)
    (hv : (pureZeroLevels N p n B).card = padicValNat p B.card)
    (hb : p^((pureZeroLevels N p n B).card-1)*m < A.card)
    (f : ZMod (p^(n-(j+1))) → ZMod p) (g : ZMod (p^j) → ZMod p) :
    IsSpectralPair N (layer A p (n-(j+1)) f) (layer B p j g) := by
  have hn := (mem_Icc.mp (pureZeroLevels_subset p n B hj.1)).2
  have hc := layer_card hp he hm hj.1 g
  have hne : (layer B p j g).Nonempty := by
    have hh := card_pos.mpr h.symm.1
    rw [← hc] at hh
    exact card_pos.mp (Nat.pos_of_mul_pos_left hh)
  have ho (u : ZMod (p^(n-(j+1))) → ZMod p) :
      ∀ x ∈ layer A p (n-(j+1)) u, ∀ y ∈ layer A p (n-(j+1)) u, x ≠ y →
        ∑ b ∈ layer B p j g, charPair N b (x-y) = 0 := by
    intro x hx y hy hne
    apply layer_orth hp hp2 he hm h hj hv hb (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne
    rw [block_iff hp he hn,block_iff hp he (show j ≤ n by omega)]
    have hl := layer_step u hx hy
    rwa [show n-(j+1)+1 = n-j by omega] at hl
  have ha := layer_exact_card f (hc.trans h.2.1.symm) (fun u => orth_card_le hne (ho u))
  exact IsSpectralPair.symm ⟨hne,ha.symm,ho f⟩

omit [NeZero m] in
theorem erased_levels (hp : p.Prime) (he : N = m*p^n) (hm : p.Coprime m)
    (hj : LastLevel N p n (j+1) B) (hc : p.Coprime c)
    (hv : (pureZeroLevels N p n B).card = v+1) (g : ZMod (p^j) → ZMod p)
    (hk : (layer B p j g).card = p^v*c) (hne : (layer B p j g).Nonempty) :
    pureZeroLevels N p n (layer B p j g) = (pureZeroLevels N p n B).erase (j+1) := by
  have hn : p^n ∣ N := by rw [he]; exact dvd_mul_left ..
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨hij,hi'⟩ := mem_erase.mp hi
    have hle := hj.2 _ hi'
    have hmem := pureZeroLevels_subset p n B hi'
    have ho := order_div ((pow_dvd_pow p (mem_Icc.mp hmem).2).trans hn)
    rw [pureZero_iff hn hmem ho]
    exact layer_pure hp he hm hj.1 g (ho.symm ▸ pow_dvd_pow p (by omega : i ≤ j))
      ((pureZero_iff hn hmem ho).mp hi')
  · have hl := pureZeroLevels_card_le hp hn hne
    have hcp : c ≠ 0 := right_ne_zero_of_mul (hk ▸ (card_pos.mpr hne).ne' : p^v*c ≠ 0)
    rw [hk,valuation_mul_pow hp hc hcp] at hl
    rwa [card_erase_of_mem hj.1,hv,Nat.add_sub_cancel]

end FugledeCyclic
