module

public import HerzogSchonheim.Projected
public import HerzogSchonheim.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Counting exclusions from a small permutation action

A rejected projected index excludes all its multiples by numbers prime
to the permitted small primes. These classes are disjoint, and their
weights use just the small primes even when other exponents are unbounded.
-/

public section
namespace HerzogSchonheim
open Finset
variable {n : ℕ} {D E : Finset ℕ}

private theorem sieve_price (hn : 0 < n) {t : ℕ} (ht : 0 < t)
    (he : ∀ e ∈ E, e ∣ n ∧ e ∣ t ^ 4)
    (hmiss : ∀ e ∈ E, ∀ y, (n.gcd t).Coprime y → ∀ d ∈ D, ¬d ∣ e*y)
    {k : ℕ} (hk : k ∣ n) (hu : ∀ d ∈ D, k ∣ d) (hu' : ∀ e ∈ E, k ∣ e) :
    cost n D + rate t * ∑ e ∈ E, (e:ℚ)⁻¹ ≤ (k:ℚ)⁻¹ := by
  let m := n.gcd t
  let M := n^2
  let A (e : ℕ) := ((range (M/e)).filter (m.Coprime ·)).image (e * ·)
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hn
  have div (e : ℕ) (h : e ∈ E) : e*m ∣ M := by
    rw [show M = n*n from sq n]
    exact Nat.mul_dvd_mul (he e h).1 (Nat.gcd_dvd_left _ _)
  have dM (e : ℕ) (h : e ∈ E) : e ∣ M := (dvd_mul_right e m).trans (div e h)
  have cop {e y : ℕ} (h : e ∈ E) (hy : m.Coprime y) : e.Coprime y := by
    by_contra hb
    obtain ⟨p,hp,hpe,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd
      (hpe.trans (he e h).1) (hp.dvd_of_dvd_pow (hpe.trans (he e h).2))) hpy hy
  have ha : (E : Set ℕ).PairwiseDisjoint A := by
    intro e h f hf hne
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,eq⟩ := mem_image.mp hx'
    exact hne (Nat.dvd_antisymm
      ((cop h (mem_filter.mp hv).2).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right e u))
      ((cop hf (mem_filter.mp hu).2).dvd_of_dvd_mul_right (eq ▸ dvd_mul_right f v)))
  have count (e : ℕ) (h : e ∈ E) :
      ((A e).card : ℚ) = (M : ℚ) * rate m * (e : ℚ)⁻¹ := by
    have ep := Nat.pos_of_dvd_of_pos (he e h).1 hn
    have hdiv := Nat.dvd_div_of_mul_dvd (div e h)
    have hc := coprime_count m (M/e/m)
    rw [Nat.div_mul_cancel hdiv] at hc
    unfold A
    rw [card_image_of_injective _ (fun x y eq => Nat.eq_of_mul_eq_mul_left ep eq), hc,
      Nat.cast_mul, totient_rate, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdiv,
      Nat.cast_div (dM e h) (by positivity)]
    ring
  have hdis : Disjoint (hits M D) (E.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_,d,hd,hdx⟩ := mem_hits.mp hx
    obtain ⟨e,h,ha'⟩ := mem_biUnion.mp hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
    exact hmiss e h y (mem_filter.mp hy).2 d hd hdx
  have sub : hits M D ∪ E.biUnion A ⊆ hits M {k} := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hl,d,hd,hdx⟩ := mem_hits.mp hx
      exact mem_hits.mpr ⟨hl,k,mem_singleton_self _,(hu d hd).trans hdx⟩
    obtain ⟨e,h,ha'⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
    refine mem_hits.mpr ⟨?_,k,mem_singleton_self _,dvd_mul_of_dvd_left (hu' e h) y⟩
    exact (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hy).1)
      (Nat.pos_of_dvd_of_pos (he e h).1 hn)).trans_eq (Nat.mul_div_cancel' (dM e h))
  have hle := card_le_card sub
  rw [card_union_of_disjoint hdis,card_biUnion ha] at hle
  have hq := Nat.cast_le (α := ℚ) |>.mpr hle
  rw [Nat.cast_add,Nat.cast_sum,sum_congr rfl count,← mul_sum] at hq
  have hpos : (0 : ℚ) < M := Nat.cast_pos.mpr (pow_pos hn _)
  rw [← cost_one hn hk, cost, cost, ← Nat.cast_pow]
  apply le_trans _ (div_le_div_of_nonneg_right hq hpos.le)
  rw [add_div, mul_assoc (M : ℚ), mul_div_cancel_left₀ _ hpos.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (rate_anti (Nat.gcd_dvd_right n t) ht) (sum_nonneg fun _ _ => by positivity))

theorem projected_price (hn : 0 < n) (h5 : ¬5 ∣ n) (hd : ∀ d ∈ D, d ∣ n)
    (hl : Linked D) {a : ℕ} (hm : a ∈ D)
    {t : ℕ} (ht : 0 < t) (ht' : ∀ p ∈ range (a+1), Nat.Prime p → p ≠ 5 → p ∣ t)
    {k : ℕ} (hk : k ∣ n) (hu : ∀ d ∈ D, k ∣ d)
    (E I : Finset ℕ) (he : ∀ e ∈ E, e ∣ n ∧ e ∣ t^4 ∧ k ∣ e)
    (hI : ∀ i ∈ I, i ∣ n ∧ k ∣ i)
    (hs : ∀ e ∈ E, ∀ j ∈ range (e+1), 5 ≤ j → j ∣ e → (a = 8 → j ≠ 6) →
        (a = 6 → j ≠ 8) → False)
    (hsi : ∀ e ∈ E, ∀ i ∈ I, i ∣ t^4 ∧ ¬i ∣ e)
    (hi : ∀ i ∈ I, ∀ d ∈ D, ¬d ∣ i) :
    cost n D + rate n * ∑ i ∈ I, (i:ℚ)⁻¹ + rate t * ∑ e ∈ E, (e:ℚ)⁻¹ ≤ (k:ℚ)⁻¹ := by
  have hI' := cost_add hn hd (fun i h => (hI i h).1) hi
  refine le_trans (add_le_add_left hI' _) ?_
  refine sieve_price hn ht (fun e h => ⟨(he e h).1,(he e h).2.1⟩) ?_ hk
    (fun d h => (mem_union.mp h).elim (hu d) (fun h => (hI d h).2)) (fun e h => (he e h).2.2)
  intro e he' y hy d hd' hde
  rcases mem_union.mp hd' with h | h
  · obtain ⟨j,hj,hjd,hja,_,h8,h6⟩ := hl a hm d h
    have hjy : j.Coprime y := by
      by_contra hb
      obtain ⟨p,hp,hpj,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
      have hpn := hpj.trans (hjd.trans (hd d h))
      have hpa := hp.dvd_factorial.mp (hpj.trans hja)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hpn
        (ht' p (mem_range.mpr (by omega)) hp (fun eq => h5 (eq ▸ hpn)))) hpy hy
    have hje := hjy.dvd_of_dvd_mul_right (hjd.trans hde)
    exact hs e he' j (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_dvd_of_pos (he e he').1 hn) hje))) hj hje h8 h6
  · apply (hsi e he' d h).2
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hde
    by_contra hb
    obtain ⟨p,hp,hpd,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd (hpd.trans (hI d h).1)
      (hp.dvd_of_dvd_pow (hpd.trans (hsi e he' d h).1))) hpy hy

end HerzogSchonheim
