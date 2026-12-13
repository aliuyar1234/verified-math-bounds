module

public import HerzogSchonheim.Sieve
import all HerzogSchonheim.SparseCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The three primes above three, when five is absent -/

@[expose] public section
namespace HerzogSchonheim
open Finset

def tailPrimes (n : ℕ) := (n.primeFactors.erase 2).erase 3

theorem tail_mem {p n : ℕ} (h : p ∈ tailPrimes n) :
    p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 3 := by
  obtain ⟨h3,h⟩ := mem_erase.mp h
  obtain ⟨h2,h⟩ := mem_erase.mp h
  exact ⟨Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h,h2,h3⟩

theorem large_tail {p n : ℕ} (h5 : ¬5 ∣ n) (h : p ∈ tailPrimes n) : 7 ≤ p := by
  obtain ⟨hp,hd,h2,h3⟩ := tail_mem h
  have sm : ∀ q ∈ range 7, Nat.Prime q → q = 2 ∨ q = 3 ∨ q = 5 := by decide
  exact le_of_not_gt fun hl => (sm p (mem_range.mpr hl) hp).elim h2
    (fun h => h.elim h3 (fun e => h5 (e ▸ hd)))

theorem tail_estimate {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (h5 : ¬5 ∣ n)
    (hc : n.primeFactors.card ≤ 5) :
    240/1001 ≤ rate n ∧ 972/1001 ≤ sparseRate (tailPrimes n) := by
  have h2 := Nat.prime_two.mem_primeFactors (dvd_trans (by decide : 2 ∣ 6) h6) hn.ne'
  have h3 := Nat.prime_three.mem_primeFactors (dvd_trans (by decide : 3 ∣ 6) h6) hn.ne'
  have h3' : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have hs : (tailPrimes n).card ≤ 3 := by
    unfold tailPrimes
    rw [card_erase_of_mem h3',card_erase_of_mem h2]
    omega
  have h : Floor 7 3 (720 / 1001) (972 / 1001) := by
    apply floor_step floor11 <;> first | decide | norm_num
  obtain ⟨he,hsp⟩ := h (tailPrimes n) hs (fun _ hp => ⟨(tail_mem hp).1,large_tail h5 hp⟩)
  refine ⟨?_,hsp⟩
  unfold rate
  rw [← mul_prod_erase _ _ h2,← mul_prod_erase _ _ h3']
  unfold emptyRate tailPrimes at he
  push_cast
  linarith

def doubleTail (n d : ℕ) : Prop :=
  ∃ p ∈ tailPrimes n, ∃ q ∈ tailPrimes n, p ≠ q ∧ p ∣ d ∧ q ∣ d

/-- Count residues coprime to one small prime that have two tail factors. -/
theorem doubleTail_count {n k M : ℕ} (hm : n ∣ M) (hkn : k ∈ n.primeFactors)
    (hk : k = 2 ∨ k = 3) (D : Finset ℕ) (hd : D ⊆ range M)
    (hv : ∀ x ∈ D, ¬ k ∣ x ∧ doubleTail n x) :
    (D.card : ℚ) ≤ M * ((1 - (k:ℚ)⁻¹) * (1 - sparseRate (tailPrimes n))) := by
  let T := tailPrimes n
  let S := insert k T
  let E := avoid M S
  let A (p : ℕ) := avoid M (S.erase p) \ E
  have hk' : k ∉ T := by rcases hk with rfl | rfl <;> simp [T,tailPrimes]
  have subT : T ⊆ S := subset_insert k T
  have hs : S ⊆ n.primeFactors := insert_subset hkn
    ((erase_subset _ _).trans (erase_subset _ _))
  have hp (p : ℕ) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (hs h)
  have hp' (p q : ℕ) (h : q ∈ S.erase p) := hp q (mem_of_mem_erase h)
  have hdiv : (∏ p ∈ S, p) ∣ M := by
    exact (prod_dvd_prod_of_subset _ _ (fun x => x) hs).trans
      ((Nat.prod_primeFactors_dvd n).trans hm)
  have sub (p : ℕ) : E ⊆ avoid M (S.erase p) := by
    intro x h
    obtain ⟨hl,ha⟩ := (avoid_iff hp).mp h
    exact (avoid_iff (hp' p)).mpr ⟨hl,fun q hq => ha q (mem_of_mem_erase hq)⟩
  have count (p : ℕ) (h : p ∈ T) : ((A p).card : ℚ) =
      M * ((p : ℚ)⁻¹ * emptyRate (S.erase p)) := by
    have hu := (prod_dvd_prod_of_subset _ _ (fun x => x) (erase_subset p S)).trans hdiv
    have hc : ((A p).card : ℚ) + E.card = (avoid M (S.erase p)).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (sub p)
    have hz : (E.card : ℚ) = M * emptyRate S := avoid_count hp hdiv
    have he : emptyRate S = (1 - (p : ℚ)⁻¹) * emptyRate (S.erase p) := by
      unfold emptyRate
      rw [← mul_prod_erase _ _ (subT h)]
    rw [hz,he,avoid_count (hp' p) hu] at hc
    linarith
  have hdvd {p x : ℕ} (h : x ∈ A p) : p ∣ x := by
    obtain ⟨h,he⟩ := mem_sdiff.mp h
    obtain ⟨hl,ha⟩ := (avoid_iff (hp' p)).mp h
    by_contra ht
    apply he
    refine (avoid_iff hp).mpr ⟨hl, fun q hq => ?_⟩
    by_cases hqp : q = p
    · exact hqp ▸ ht
    exact ha q (mem_erase.mpr ⟨hqp,hq⟩)
  have hdis : (T : Set ℕ).PairwiseDisjoint A := by
    intro p hp₁ q _ hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      ((avoid_iff (hp' q)).mp (mem_sdiff.mp h').1).2 p
        (mem_erase.mpr ⟨hne,subT hp₁⟩) (hdvd h)
  have hedis : Disjoint E (T.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x h hx => ?_
    obtain ⟨p,_,ha⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp ha).2 h
  have hrate : emptyRate S + ∑ p ∈ T, (p : ℚ)⁻¹ * emptyRate (S.erase p) =
      (1 - (k:ℚ)⁻¹) * sparseRate T := by
    have hi := sparse_insert hk'
    unfold sparseRate at hi ⊢
    rw [sum_insert hk',erase_insert hk'] at hi
    unfold S
    linarith
  have heq : ((E ∪ T.biUnion A).card : ℚ) = M * ((1 - (k:ℚ)⁻¹) * sparseRate T) := by
    rw [card_union_of_disjoint hedis,card_biUnion hdis,Nat.cast_add,Nat.cast_sum,
      show (E.card : ℚ) = M * emptyRate S from avoid_count hp hdiv,sum_congr rfl count,
      ← mul_sum,← mul_add,hrate]

  let B := avoid M {k}
  have hb : (B.card : ℚ) = M * (1 - (k:ℚ)⁻¹) := by
    have hu := avoid_count (M := M) (S := {k})
      (fun p h => (mem_singleton.mp h).symm ▸ Nat.prime_of_mem_primeFactors hkn)
      (by simpa using (Nat.dvd_of_mem_primeFactors hkn).trans hm)
    simpa [B,emptyRate] using hu
  have kin {x : ℕ} (hx : x < M) (h : ¬k ∣ x) : x ∈ B := by
    apply (avoid_iff (fun p h => (mem_singleton.mp h).symm ▸ Nat.prime_of_mem_primeFactors hkn)).mpr
    exact ⟨hx,fun q hq => (mem_singleton.mp hq).symm ▸ h⟩
  have hsub : E ∪ T.biUnion A ⊆ B := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hl,hu⟩ := (avoid_iff hp).mp h
      exact kin hl (hu k (mem_insert_self _ _))
    obtain ⟨p,hp₁,ha⟩ := mem_biUnion.mp h
    obtain ⟨hl,hu⟩ := (avoid_iff (hp' p)).mp (mem_sdiff.mp ha).1
    exact kin hl (hu k (mem_erase.mpr ⟨fun e => hk' (e.symm ▸ hp₁),mem_insert_self _ _⟩))
  have hno : Disjoint D (E ∪ T.biUnion A) := by
    refine Finset.disjoint_left.mpr fun x h hx => ?_
    obtain ⟨_,r,hr,s,hs',hrs,hrd,hsd⟩ := hv x h
    rcases mem_union.mp hx with h | h
    · exact ((avoid_iff hp).mp h).2 r (subT hr) hrd
    obtain ⟨p,_,ha⟩ := mem_biUnion.mp h
    have hh := ((avoid_iff (hp' p)).mp (mem_sdiff.mp ha).1).2
    by_cases he : r = p
    · subst p
      exact hh s (mem_erase.mpr ⟨hrs.symm,subT hs'⟩) hsd
    exact hh r (mem_erase.mpr ⟨he,subT hr⟩) hrd
  have hd' : D ⊆ B := fun x h => kin (mem_range.mp (hd h)) (hv x h).1
  have h := card_le_card (union_subset hd' hsub)
  rw [card_union_of_disjoint hno] at h
  have hq := (Nat.cast_le (α := ℚ)).mpr h
  rw [Nat.cast_add,heq,hb] at hq
  linarith

theorem doubleTail_cost {n k t : ℕ} (hn : 0 < n) (hkn : k ∣ n) (hk : k = 2 ∨ k = 3)
    (htn : t ∣ n) (ht : t = 1 ∨ t = 3) {D : Finset ℕ}
    (hd : ∀ d ∈ D, k ∣ d ∨ (t ∣ d ∧ doubleTail n d)) :
    cost n D ≤ (k:ℚ)⁻¹ + ((1 - (k:ℚ)⁻¹) * (1 - sparseRate (tailPrimes n))) / t := by
  classical
  have hkp : k.Prime := by rcases hk with rfl | rfl <;> decide
  have htp := Nat.pos_of_dvd_of_pos htn hn
  let M := n^2
  let A := hits M D \ hits M {k}
  have he (x : ℕ) (hx : x ∈ A) : x < M ∧ ¬k ∣ x ∧ t ∣ x ∧ doubleTail n x := by
    obtain ⟨h,hk'⟩ := mem_sdiff.mp hx
    obtain ⟨hl,d,hD,hdx⟩ := mem_hits.mp h
    have hne : ¬k ∣ x := fun h => hk' (mem_hits.mpr ⟨hl,k,mem_singleton_self _,h⟩)
    obtain ⟨ht',r,hr,s,hs,hrs,hrd,hsd⟩ := (hd d hD).resolve_left (fun h => hne (h.trans hdx))
    exact ⟨hl,hne,ht'.trans hdx,r,hr,s,hs,hrs,hrd.trans hdx,hsd.trans hdx⟩
  have hm : t ∣ M := by rw [show M = n*n from sq n]; exact dvd_mul_of_dvd_left htn _
  have hn' : n ∣ M/t := Nat.dvd_div_of_mul_dvd (by rw [show M = n*n from sq n];exact Nat.mul_dvd_mul htn dvd_rfl)
  let F := A.image (· / t)
  have heq : F.card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    simpa only [Nat.div_mul_cancel (he x hx).2.2.1, Nat.div_mul_cancel (he y hy).2.2.1] using
      congrArg (fun z : ℕ => z * t) e
  have hsub : F ⊆ range (M/t) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul htp).mpr
      (by rw [Nat.div_mul_cancel hm];exact (he x hx).1))
  have cut {x r : ℕ} (h : t ∣ x) (hr : r ∈ tailPrimes n) (hrx : r ∣ x) : r ∣ x/t := by
    have hrt : r.Coprime t := by
      rcases ht with rfl | rfl
      · exact Nat.coprime_one_right _
      exact (Nat.coprime_primes (tail_mem hr).1 Nat.prime_three).mpr (tail_mem hr).2.2.2
    exact Nat.dvd_div_of_mul_dvd (hrt.symm.mul_dvd_of_dvd_of_dvd h hrx)
  have hu := doubleTail_count hn' (hkp.mem_primeFactors hkn hn.ne') hk F hsub (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨_,h₁,h₂,r,hr,s,hs,hrs,hrx,hsx⟩ := he x hx
    exact ⟨fun e => h₁ (e.trans (Nat.div_dvd_of_dvd h₂)),r,hr,s,hs,hrs,
      cut h₂ hr hrx,cut h₂ hs hsx⟩)
  rw [heq,Nat.cast_div hm (by positivity)] at hu
  have hv : (hits M D).card ≤ (hits M {k}).card + A.card := by
    unfold A
    have := card_sdiff_add_card_inter (hits M D) (hits M {k})
    have := card_le_card (inter_subset_right (s₁ := hits M D) (s₂ := hits M {k}))
    omega
  have hw := (Nat.cast_le (α := ℚ)).mpr hv
  rw [Nat.cast_add] at hw
  have hc := (cost_le hn).mp (cost_one hn hkn).le
  apply (cost_le hn).mpr
  rw [← Nat.cast_pow] at hc ⊢
  change _ ≤ (M:ℚ) * _ at hc ⊢
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu,hw,hc]

theorem odd_exclusion {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n)
    {D : Finset ℕ} (hd : ∀ d ∈ D, 2 ∣ d ∨
      ∃ p ∈ tailPrimes n, ∃ q ∈ tailPrimes n, p ≠ q ∧ p ∣ d ∧ q ∣ d) :
    cost n D ≤ 1 - sparseRate (tailPrimes n) / 2 := by
  have h := doubleTail_cost hn h2 (.inl rfl) (one_dvd n) (.inl rfl) (D := D)
    (fun d h => (hd d h).imp_right fun hh => ⟨one_dvd _,hh⟩)
  push_cast at h
  linarith

end HerzogSchonheim
