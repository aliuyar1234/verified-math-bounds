import FugledeCyclic.Erasure

namespace FugledeCyclic
open Finset
variable {N p n q a m j : ℕ} [NeZero N] [NeZero p] {B D : Finset (ZMod N)}

theorem other_levels (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : N = m*p^n) (hm : p.Coprime m) (hj : j+1 ∈ pureZeroLevels N p n B)
    (hd : q^a ∣ N) (hv : padicValNat q N = a)
    (ht : ∀ g, TilesWith N (layer B p j g) D) (f : ZMod (p^j) → ZMod p) :
    pureZeroLevels N q a (layer B p j f) = pureZeroLevels N q a B := by
  have hc := layer_card hp he hm hj f
  have hk : B.card ≠ 0 := by
    rw [← hc]; exact mul_ne_zero hp.ne_zero (card_pos.mpr (ht f).1).ne'
  apply eq_of_subset_of_card_le
  · intro i hi
    have hh (t : ZMod p) : i ∈ pureZeroLevels N q a (layer B p j (fun z => f z+t)) := by
      rw [(ht _).partition hq hd hv,← (ht f).partition hq hd hv]
      exact hi
    have hi' := pureZeroLevels_subset q a _ hi
    apply mem_filter.mpr
    refine ⟨hi',?_⟩
    rw [← layers_sum B f]
    exact sum_eq_zero fun t _ => (mem_filter.mp (hh t)).2
  · have hl := pureZeroLevels_card_le hq hd (card_pos.mp (Nat.pos_of_ne_zero hk))
    have : Fact q.Prime := ⟨hq⟩
    have hh : ¬q ∣ p := fun d => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp d).symm
    rw [(ht f).pure_card hq hd hv]
    rw [← hc,padicValNat.mul hp.ne_zero (card_pos.mpr (ht f).1).ne',
      padicValNat.eq_zero_of_not_dvd hh,zero_add] at hl
    exact hl

end FugledeCyclic
