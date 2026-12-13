module

public import HerzogSchonheim.LiftEight
public import HerzogSchonheim.Chosen
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The whole local family, including the parts divisible by the fifth prime -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

structure Family (n p : ℕ) (H : ι → Subgroup G) (g : ι → G) : Prop extends Fifth n p where
  div : Nat.card G ∣ n
  min : ∀ U : Subgroup G, U ≠ ⊤ → 7 ≤ U.index
  part : IsPartition H g
  proper : ∀ i, H i ≠ ⊤

noncomputable def marked (H : ι → Subgroup G) := univ.filter (fun i => Mark (H i))

def Price29 (n : ℕ) (H : ι → Subgroup G) : Prop :=
  FifthPrice n (indices H univ) (indices H (marked H)) (mass H (marked H))

noncomputable def enriched (H : ι → Subgroup G) := univ.filter (fun i => Chosen (H i))

noncomputable def added (H : ι → Subgroup G) := univ.filter (fun i => Added (H i))

def Local29 (n : ℕ) (H : ι → Subgroup G) : Prop :=
  EnrichedPrice n (indices H univ) (indices H (marked H)) (indices H (enriched H))
    (mass H (marked H)) (mass H (enriched H)) (mass H (added H))

namespace Family
variable (W : Family n p H g)
include W

omit [Finite G] [Fintype ι] in
theorem order (i : ι) : (H i).index ∣ n := (H i).index_dvd_card.trans W.div

omit [Finite G] [Fintype ι] in
theorem lower (i : ι) : 7 ≤ (H i).index := W.min _ (W.proper i)

omit [Finite G] [Fintype ι] in
theorem posi (i : ι) : 0 < (H i).index := lt_of_lt_of_le (by decide) (W.lower _)

omit [Finite G] [Fintype ι] in
theorem absent (q : ℕ) (hq : q.Prime) (hl : 7 < q) (hu : q < 29) : ¬q ∣ n := by
  intro hd
  have hh := hq.mem_primeFactors hd W.pos.ne'
  rw [W.primes] at hh
  simp at hh
  have := W.large
  omega

omit [Finite G] [Fintype ι] in
theorem support {d : ℕ} (h : d ∣ n) (q : ℕ) (hq : q.Prime) (hd : q ∣ d) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = p := by
  have hh := hq.mem_primeFactors (hd.trans h) W.pos.ne'
  simpa [W.primes] using hh

omit [Fintype ι] in
theorem no_twelve {A : Subgroup G} (h : A.index = 12) : False :=
  W.absent 11 (by decide) (by decide) (by decide)
    ((twelve_eleven W.min h).trans (A.normalCore.index_dvd_card.trans W.div))

omit [Fintype ι] in
theorem shared {j k : ι} : ∃ q, (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = p) ∧
    q ∣ (H j).index ∧ q ∣ (H k).index := by
  have hn : ¬(H j).index.Coprime (H k).index := by
    by_cases h : j = k
    · subst k
      exact Nat.not_coprime_of_dvd_of_dvd ((by decide : 1 < 7).trans_le (W.lower j))
        dvd_rfl dvd_rfl
    exact W.part.not_coprime h
  obtain ⟨q,hq,hqj,hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ⟨q,W.support (W.order j) _ hq hqj,hqj,hqk⟩

omit [Fintype ι] in
theorem power {q k : ℕ} (hq : q.Prime) {i : ι} (hi : (H i).index = q^k) (j : ι) :
    q ∣ (H j).index := by
  by_cases e : i = j
  · subst j
    rw [hi]
    have := W.lower i
    exact dvd_pow_self q (by intro h;rw [hi,h,pow_zero] at this;omega)
  obtain ⟨r,hr,hri,hrj⟩ := Nat.Prime.not_coprime_iff_dvd.mp (W.part.not_coprime e)
  rw [hi] at hri
  exact (Nat.prime_dvd_prime_iff_eq hr hq |>.mp (hr.dvd_of_dvd_pow hri)) ▸ hrj

omit W [Finite G] in
theorem beta (H : ι → Subgroup G) : 0 ≤ mass H (marked H) := sum_nonneg fun _ _ => by positivity

theorem witness {i : ι} (hi : Mark (H i)) :
    7 * ((H i).index:ℚ)⁻¹ ≤ mass H (marked H) := mark_mass W.part W.min hi

omit [Finite G] in
theorem calc_list (L : List ℕ) (ht : checkList L 1 = true)
    (hd : ∀ a ∈ L, a ∣ 210^8)
    (hc : ∀ i, ∃ a ∈ L, Implies (theta n) (H i).index a) :
    density (theta n) (indices H univ) id ≤ valueList L 1 := by
  rw [← W.toFifth.tab L hd ht]
  apply avg_mono
  intro x
  apply flag_mono
  rintro ⟨d,h,hx⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨a,ha,hh⟩ := hc i
  exact ⟨a,List.mem_toFinset.mpr ha,hh x hx⟩

omit [Finite G] in
theorem direct (L : List ℕ) (ht : checkList L 1 = true)
    (hd : ∀ a ∈ L, a ∣ 210^8) (hc : ∀ j, ByList L (H j).index) :
    density (theta n) (indices H univ) id ≤ valueList L 1 := by
  refine W.calc_list L ht hd ?_
  intro i
  obtain ⟨a,ha,hh⟩ := hc i
  exact ⟨a,ha,fun x => pass_dvd (Nat.pos_of_dvd_of_pos (hd a ha) (by decide))
    (W.posi _) hh x⟩

omit W [Finite G] in
theorem mass_mono (H : ι → Subgroup G) : mass H (marked H) ≤ mass H (enriched H) :=
  sum_le_sum_of_subset_of_nonneg (show marked H ⊆ enriched H from
    fun j h => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp h).2⟩)
    (fun _ _ _ => by positivity)

omit W [Finite G] in
theorem added_mono (H : ι → Subgroup G) : mass H (enriched H) ≤ mass H (added H) :=
  sum_le_sum_of_subset_of_nonneg (show enriched H ⊆ added H from
    fun j h => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp h).2⟩)
    (fun _ _ _ => by positivity)

omit W [Finite G] in
theorem enriched_index (H : ι → Subgroup G) (d : ℕ) (hd : d ∈ indices H (enriched H)) :
    d ∈ indices H (marked H) ∨ 56 ∣ d := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  rcases (mem_filter.mp hj).2 with hm | hm
  · exact .inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩)
  exact .inr hm.1

omit [Finite G] in
theorem upgrade (h : Price29 n H) : Local29 n H :=
  W.toFifth.augment h (mass_mono H) (added_mono H) (enriched_index H)
    (fun d hd => by obtain ⟨j,_,rfl⟩ := mem_image.mp hd;exact W.posi _)

theorem factor {i : ι} (hi : (H i).index = 8) (hf : HasSevenFactor (H i)) :
    Local29 n H := by
  refine W.toFifth.eight_rows (beta H) (mass_mono H) (added_mono H) ?_ ?_ (enriched_index H) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    by_cases h : Mark (H j)
    · exact .inl (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    by_cases he : i = j
    · exact .inr (by rw [← he,hi])
    exact .inr (marked_eight W.min hi hf h (W.part.disjoint he))
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact W.posi _
  · intro d hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    exact W.posi _
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    have h : Mark (H j) := (mem_filter.mp hj).2
    exact ⟨W.order _,(by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd
      (W.power Nat.prime_two (k := 3) hi j) h.dvd,W.witness h⟩
  · intro hd
    obtain ⟨k,_,hk⟩ := mem_image.mp hd
    exact chosen_98 W.part W.min hi hk
  intro hd
  obtain ⟨k,_,hk⟩ := mem_image.mp hd
  exact added_70 W.part W.min hi hk hf

end Family
end HerzogSchonheim.Exponents
