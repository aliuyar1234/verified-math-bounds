module

public import HerzogSchonheim.SparseCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An Euler-product extension when six divides the order

The estimate at index six is different depending on whether that index
occurs. If it occurs, every local index shares a prime with six. Otherwise
the whole gcd class of six can be removed from the mixed-support estimate.
-/

public section
namespace HerzogSchonheim
open Finset
universe u v

private theorem sparse_quadratic (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) :
    0 ≤ emptyRate S ∧ emptyRate S ≤ 1 ∧
    emptyRate S * (2 - emptyRate S) ≤ sparseRate S := by
  induction S using Finset.induction_on with
  | empty => norm_num [sparseRate, emptyRate]
  | @insert p S hp ih =>
    obtain ⟨hl, hu, hs⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (h p (mem_insert_self _ _)).pos
    have hz : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
    have hi := inv_le_one_of_one_le₀ h1
    have hn := sub_nonneg.mpr hi
    rw [sparse_insert hp, show emptyRate (insert p S) = (1 - (p : ℚ)⁻¹) * emptyRate S from prod_insert hp]
    refine ⟨mul_nonneg hn hl, (mul_le_of_le_one_left hl (sub_le_self _ hz)).trans hu, ?_⟩
    have hpos := mul_nonneg hz (mul_nonneg hl
      (sub_nonneg.mpr ((mul_le_of_le_one_left hl (sub_le_self _ hz)).trans hu)))
    linarith only [mul_le_mul_of_nonneg_left hs hn, hpos]

private theorem sparse_with_six {n : ℕ} (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors)
    (hr : 4 / 15 ≤ rate n) :
    1 ≤ sparseRate n.primeFactors + rate n / 6 + rate n := by
  let T := (n.primeFactors.erase 2).erase 3
  have h3' : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide, h3⟩
  have he : n.primeFactors = insert 2 (insert 3 T) := by
    unfold T
    rw [insert_erase h3', insert_erase h2]
  have h2' : 2 ∉ insert 3 T := by simp [T]
  have ht : 3 ∉ T := notMem_erase _ _
  have hx : rate n = 1 / 3 * emptyRate T := by
    change emptyRate n.primeFactors = _
    rw [he]
    unfold emptyRate
    rw [prod_insert h2', prod_insert ht]
    push_cast
    ring
  have hy : sparseRate n.primeFactors = 1 / 3 * sparseRate T + 1 / 2 * emptyRate T := by
    rw [he, sparse_insert h2', sparse_insert ht,
      show emptyRate (insert 3 T) = (1 - ((3 : ℕ) : ℚ)⁻¹) * emptyRate T from prod_insert ht]
    push_cast
    ring
  have hp (p : ℕ) (h : p ∈ T) := Nat.prime_of_mem_primeFactors
    (mem_of_mem_erase (mem_of_mem_erase h))
  obtain ⟨_, hu, hl⟩ := sparse_quadratic T hp
  have h0 : 4 / 5 ≤ emptyRate T := by linarith
  have hn := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hu)
  linarith

private theorem mixed_without_six {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (hr : 4 / 15 ≤ rate n)
    {D : Finset ℕ} (hd : ∀ d ∈ D, d ∣ n)
    (hm : ∀ d ∈ D, ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ d ∧ s ∣ d)
    (h : 6 ∉ D) : ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n := by
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 6) h6) hn.ne'
  have h3 := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 6) h6) hn.ne'
  have hsp := sparse_with_six h2 h3 hr
  have hi := sparse_exclusion hn (D := insert 6 D)
    (fun d hmem => by rcases mem_insert.mp hmem with rfl | he; exact h6; exact hd d he)
    (fun d hmem => by
      rcases mem_insert.mp hmem with rfl | he
      · exact ⟨2,3,Nat.prime_two,Nat.prime_three,by decide,by decide,by decide⟩
      · exact hm d he)
  let A := (range (n ^ 2)).filter fun x => (n ^ 2).gcd x = 6
  have hdis : Disjoint (hits (n ^ 2) D) A := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_, d, hD, hdx⟩ := mem_hits.mp hx
    have hv : d ∣ 6 := by
      rw [← (mem_filter.mp hx').2]
      exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_of_dvd_left (hd d hD) _) hdx
    obtain ⟨r,s,hr,hs,hrs,hrd,hsd⟩ := hm d hD
    have hlo := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hv (by decide : 0 < 6))
      (((Nat.coprime_primes hr hs).mpr hrs).mul_dvd_of_dvd_of_dvd hrd hsd)
    have hmin : 6 ≤ r * s := by
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact Nat.mul_le_mul hr.two_le (by have := hr.two_le; omega : 3 ≤ s)
      · exact Nat.mul_le_mul (by have := hs.two_le; omega : 3 ≤ r) hs.two_le
    exact h ((le_antisymm (Nat.le_of_dvd (by decide : 0 < 6) hv) (hmin.trans hlo)) ▸ hD)
  have hc : hits (n ^ 2) D ∪ A ⊆ hits (n ^ 2) (insert 6 D) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hl, d, hm', hdx⟩ := mem_hits.mp hx
      exact mem_hits.mpr ⟨hl, d, mem_insert_of_mem hm', hdx⟩
    obtain ⟨hl, he⟩ := mem_filter.mp hx
    exact mem_hits.mpr ⟨mem_range.mp hl, 6, mem_insert_self _ _, he ▸ Nat.gcd_dvd_right _ _⟩
  have hc' := card_le_card hc
  rw [card_union_of_disjoint hdis] at hc'
  have hcq : ((hits (n ^ 2) D).card : ℚ) + A.card ≤ (hits (n ^ 2) (insert 6 D)).card := by
    exact_mod_cast hc'
  unfold A at hcq
  rw [atom_weight hn h6] at hcq
  push_cast at hcq
  linarith [mul_le_mul_of_nonneg_left hsp (sq_nonneg (n : ℚ))]


private theorem mixed_with_six {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (hr : 4 / 15 ≤ rate n)
    {D : Finset ℕ} (hd : ∀ d ∈ D, d ∣ n)
    (hm : ∀ d ∈ D, ∃ r s, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ d ∧ s ∣ d)
    (hc : ∀ d ∈ D, ¬Nat.Coprime 6 d) :
    ((hits (n ^ 2) D).card : ℚ) ≤ (n : ℚ) ^ 2 * rate n := by
  let S := n.primeFactors
  let M := n ^ 2
  let E := avoid M S
  let A (p : ℕ) := avoid M (S.erase p)
  let B := (range M).filter (Nat.Coprime 6)
  have h2 : 2 ∈ S := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 6) h6) hn.ne'
  have h3 : 3 ∈ S := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 6) h6) hn.ne'
  have hp (p : ℕ) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hp' (p q : ℕ) (h : q ∈ S.erase p) := hp q (mem_of_mem_erase h)
  have hdM : (∏ p ∈ S, p) ∣ M := by
    unfold M
    rw [sq]
    exact dvd_mul_of_dvd_left (Nat.prod_primeFactors_dvd n) _
  have cnt (p : ℕ) (h : p ∈ S) :
      (1 - (p : ℚ)⁻¹) * (A p).card = (M : ℚ) * rate n := by
    have hdiv := (prod_dvd_prod_of_subset _ _ (fun x => x) (erase_subset p S)).trans hdM
    unfold A
    rw [avoid_count (hp' p) hdiv, mul_left_comm]
    unfold rate emptyRate
    rw [← mul_prod_erase _ _ h]
  have hE : (E.card : ℚ) = M * rate n := avoid_count hp hdM
  have hB : (B.card : ℚ) = M * (1 / 3 : ℚ) := by
    have hdiv : 6 ∣ M := by unfold M; rw [sq]; exact dvd_mul_of_dvd_left h6 _
    have ht : B.card = M / 6 * Nat.totient 6 := by
      simpa only [B, Nat.div_mul_cancel hdiv] using coprime_count 6 (M / 6)
    rw [ht, Nat.cast_mul, Nat.cast_div hdiv (by norm_num : (6 : ℕ) ≠ (0 : ℚ)),
      show Nat.totient 6 = 2 by decide]
    push_cast
    ring
  have hincl (p : ℕ) (x : ℕ) (hx : x ∈ A p) (h : ¬p ∣ x) : x ∈ E := by
    obtain ⟨hl, hh⟩ := (avoid_iff (hp' p)).mp hx
    refine (avoid_iff hp).mpr ⟨hl, fun q hq => ?_⟩
    by_cases hqp : q = p
    · exact hqp ▸ h
    exact hh q (mem_erase.mpr ⟨hqp, hq⟩)
  have h₁ : A 2 ∩ A 3 ⊆ E := by
    intro x h
    obtain ⟨ha, hb⟩ := mem_inter.mp h
    exact hincl 2 x ha (((avoid_iff (hp' 3)).mp hb).2 2 (mem_erase.mpr ⟨by decide, h2⟩))
  have h₂ : (A 2 ∪ A 3) ∩ B ⊆ E := by
    intro x h
    obtain ⟨ha, hb⟩ := mem_inter.mp h
    have hc' := (mem_filter.mp hb).2
    rcases mem_union.mp ha with h | h
    · exact hincl 2 x h (fun hx => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (by decide) hx hc')
    · exact hincl 3 x h (fun hx => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
        (by decide) hx hc')
  have ha (p : ℕ) : Disjoint (hits M D) (A p) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_, d, hD, hdx⟩ := mem_hits.mp hx
    obtain ⟨r, s, hr, hs, hrs, hrd, hsd⟩ := hm d hD
    have hu := ((avoid_iff (hp' p)).mp hx').2
    by_cases h : r = p
    · subst p
      exact hu s (mem_erase.mpr ⟨hrs.symm, hs.mem_primeFactors
        (hsd.trans (hd d hD)) hn.ne'⟩) (hsd.trans hdx)
    exact hu r (mem_erase.mpr ⟨h, hr.mem_primeFactors
      (hrd.trans (hd d hD)) hn.ne'⟩) (hrd.trans hdx)
  have hb : Disjoint (hits M D) B := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨_, d, hD, hdx⟩ := mem_hits.mp hx
    exact hc d hD ((mem_filter.mp hx').2.coprime_dvd_right hdx)
  have hsub : hits M D ∪ (A 2 ∪ A 3 ∪ B) ⊆ range M :=
    union_subset (filter_subset _ _) (union_subset (union_subset (filter_subset _ _)
      (filter_subset _ _)) (filter_subset _ _))
  have ht := card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨ha 2, ha 3⟩, hb⟩), card_range] at ht
  have hc' : (hits M D).card + (A 2).card + (A 3).card + B.card ≤ M + 2 * E.card := by
    have := card_union_add_card_inter (A 2) (A 3)
    have := card_union_add_card_inter (A 2 ∪ A 3) B
    have := card_le_card h₁
    have := card_le_card h₂
    omega
  have hq : ((hits M D).card : ℚ) + (A 2).card + (A 3).card + B.card ≤
      (M : ℚ) + 2 * E.card := by exact_mod_cast hc'
  have ha2 := cnt 2 h2
  have ha3 := cnt 3 h3
  push_cast at ha2 ha3
  rw [← Nat.cast_pow]
  change ((hits M D).card : ℚ) ≤ (M : ℚ) * rate n
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℚ) M)]

/-- An unrestricted prime-count criterion for orders divisible by six. -/
theorem repetition_of_six_rate {G : Type u} [Group G] [Finite G]
    (h6 : 6 ∣ Nat.card G) (hr : 4 / 15 ≤ rate (Nat.card G))
    {ι : Type v} [Fintype ι] (hc : 2 ≤ Fintype.card ι)
    {H : ι → Subgroup G} {g : ι → G} (P : IsPartition H g) : Repeated H := by
  let n := Nat.card G ^ 3
  have hn : 0 < n := pow_pos Nat.card_pos 3
  have h24 : 24 ∣ n := dvd_trans (by decide : 24 ∣ 6 ^ 3) (pow_dvd_pow_of_dvd h6 3)
  have hn' : 1 < n := by have := Nat.le_of_dvd hn h24; omega
  have hd : Nat.card G ∣ n := dvd_pow_self _ (by decide : 3 ≠ 0)
  have hr' : 4 / 15 ≤ rate n := by
    simpa only [n, rate, Nat.primeFactors_pow _ (by decide : 3 ≠ 0)] using hr
  refine repetition_of_local hn' hd (sufficient_mixed hn (.inl h24) hr' ?_) hc P
  intro D hD hpair hm
  by_cases h : 6 ∈ D
  · exact mixed_with_six hn (h6.trans hd) hr' hD hm (hpair 6 h)
  exact mixed_without_six hn (h6.trans hd) hr' hD hm h

end HerzogSchonheim
