module

public import HerzogSchonheim.SevenCycles
public import HerzogSchonheim.SevenFull
import all HerzogSchonheim.Clean

/-! # Prime subgroups in the alternating group on seven letters -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Subgroup Finset Equiv.Perm
open scoped Classical
abbrev Alt7 := alternatingGroup (Fin 7)

namespace Alt7
variable {M : Subgroup Alt7} {p q : ℕ}

theorem no_pair {A : Type*} [Group A] [Finite A] [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (h : ∀ g : A, orderOf g ≠ p*q)
    (P : Subgroup A) (hc : Nat.card P = p) :
    ¬q ∣ Nat.card (centralizer (P : Set A)) := by
  intro hd
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' q hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p (G := P) (by rw [hc])
  have he : Commute (x : A) (y : A) := mem_centralizer_iff.mp y.property _ x.property
  have hm := he.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [orderOf_coe,orderOf_coe,hx,hy])
  rw [orderOf_coe,orderOf_coe,hx,hy] at hm
  exact h _ hm

theorem seven_odd (P : Subgroup M) (hc : Nat.card P = 7) :
    ¬2 ∣ Nat.card (normalizer (P : Set M)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let T := P.map M.subtype
  have he : Nat.card T = 7 := (card_map_of_injective M.subtype_injective).trans hc
  let Q : Sylow 7 Alt7 := Sylow.ofCard T (by rw [he,seven_card];decide +kernel)
  have hh := seven_normalizer (X := Fin 7) (U := univ) (by simp) (by simp)
    (alternatingGroup (Fin 7)) (fun t ht => ⟨subset_univ _,mem_alternatingGroup.mp ht⟩)
    (by rw [seven_card];decide) Q
  intro hd
  have hle : (normalizer (P : Set M)).map M.subtype ≤ normalizer (T : Set Alt7) :=
    P.le_normalizer_map M.subtype
  apply hh
  exact dvd_trans (by rwa [card_map_of_injective M.subtype_injective]) (card_dvd_of_le hle)

theorem nor_seven (P : Subgroup M) (hc : Nat.card P = 7) :
    Nat.card (normalizer (P : Set M)) ∣ 21 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := centralizer (P : Set M)
  have hn := seven_odd P hc
  have hv : Nat.card V ∣ Nat.card (normalizer (P : Set M)) := card_dvd_of_le (centralizer_le_normalizer _)
  have h3 : ¬3 ∣ Nat.card V := no_pair (q := 3) (p := 7) (by decide)
    (fun g => by rw [← orderOf_coe g];exact (seven_orders _).2.2) P hc
  have h5 : ¬5 ∣ Nat.card V := by
    intro hd
    have h5' : ¬5 ∣ Nat.card V := no_pair (q := 5) (p := 7) (by decide)
      (fun g => by
        intro he
        have hcard : Nat.card (zpowers g.val) = 35 := by rw [Nat.card_zpowers,orderOf_coe,he]
        have := seven_full (zpowers g.val) (by rw [hcard];decide) (by rw [hcard];decide)
        rw [this,card_top,seven_card] at hcard
        contradiction) P hc
    exact h5' hd
  have hc' : (Nat.card V).Coprime 360 :=
    (((((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hn (h.trans hv))).pow_left 3).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2)).mul_left
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5))).symm
  have hh : Nat.card V ∣ 7 := hc'.dvd_of_dvd_mul_left
    (V.card_subgroup_dvd_card.trans (M.card_subgroup_dvd_card.trans (dvd_of_eq seven_card)))
  have ht := central_bound P hc
  rw [inf_of_le_left (centralizer_le_normalizer _)] at ht
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
    (ht.trans (mul_dvd_mul_left _ hh))

theorem nor_five (P : Subgroup M) (hc : Nat.card P = 5) (h7 : ¬7 ∣ Nat.card M) :
    Nat.card (normalizer (P : Set M)) ∣ 20 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let V := centralizer (P : Set M)
  have h2 : ¬2 ∣ Nat.card V := no_pair (q := 2) (p := 5) (by decide)
    (fun g => by rw [← orderOf_coe g];exact (seven_orders _).1) P hc
  have h3 : ¬3 ∣ Nat.card V := no_pair (q := 3) (p := 5) (by decide)
    (fun g => by rw [← orderOf_coe g];exact (seven_orders _).2.1) P hc
  have hc' : (Nat.card V).Coprime 504 :=
    (((((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 3).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2)).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (fun h =>
        h7 (h.trans V.card_subgroup_dvd_card))))).symm
  have hh : Nat.card V ∣ 5 := hc'.dvd_of_dvd_mul_left
    (V.card_subgroup_dvd_card.trans (M.card_subgroup_dvd_card.trans (dvd_of_eq seven_card)))
  have ht := central_bound P hc
  rw [inf_of_le_left (centralizer_le_normalizer _)] at ht
  exact ht.trans (mul_dvd_mul_left _ hh)

end Alt7
end HerzogSchonheim.Exponents
