module

public import HerzogSchonheim.UnionIncrement

/-! # A short certificate when encoded antichains have size at most three -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {c : Box}
    {ι : Type v} {S : Finset ι} {H : ι → Subgroup G} {g : ι → G}

def apart (f : ℕ → ℕ) (a b : ℕ) : Prop := ¬f a ∣ f b ∧ ¬f b ∣ f a
def goodDrop (n : ℕ) (L : Finset ℕ) (f : ℕ → ℕ) (a b d : ℕ) : Prop :=
  ∃ u ∈ L, u ∣ n ∧ f a ∣ f u ∧ (f b ∣ f u ∨ f d ∣ f u) ∧
    n / a.lcm b + n / a.lcm d ≤ n / u

def smallTable (n : ℕ) (L : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, apart f a b → ∀ d ∈ L, apart f a d → apart f b d →
    (∀ e ∈ L, apart f a e → apart f b e → ¬apart f d e) ∧
    (goodDrop n L f a b d ∨ goodDrop n L f b a d ∨ goodDrop n L f d a b)

theorem Valid.pair (hc : Scheme c (Nat.card G)) (H : ι → Subgroup G) (g : ι → G) (i j : ι) :
    Valid c H g {i,j} := by
  let b := Nat.lcm (H i).index (H j).index
  have hd : b ∣ Nat.card G := Nat.lcm_dvd (H i).index_dvd_card (H j).index_dvd_card
  have hp := Nat.pos_of_dvd_of_pos hd Nat.card_pos
  exact (Valid.single hc H g j).insert_of_budget hc (mem_singleton_self j) hd
    (fun x => pass_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hp
      (Nat.dvd_lcm_left _ _) x)
    (fun x => pass_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hp
      (Nat.dvd_lcm_right _ _) x) (by rw [sum_singleton])

variable {L : Finset ℕ} {f : ℕ → ℕ}

private theorem from_drop (hc : Scheme c (Nat.card G)) (H : ι → Subgroup G) (g : ι → G)
    {i j k : ι} (hjk : j ≠ k) (hj : (H j).index ∈ L) (hk : (H k).index ∈ L)
    (hi : (H i).index ∈ L)
    (hc' : ∀ a ∈ L, ∀ b ∈ L, f a ∣ f b → Implies c b a)
    (h : goodDrop (Nat.card G) L f (H i).index (H j).index (H k).index) :
    Valid c H g {i,j,k} := by
  obtain ⟨u,hu,hd,h1,h2,hb⟩ := h
  have hs : ∃ t ∈ ({j,k} : Finset ι), Implies c u (H t).index := by
    rcases h2 with h | h
    · exact ⟨j,by simp,hc' _ hj _ hu h⟩
    exact ⟨k,by simp,hc' _ hk _ hu h⟩
  obtain ⟨t,ht,h2⟩ := hs
  apply (Valid.pair hc H g j k).insert_of_budget hc ht hd (hc' _ hi _ hu h1) h2
  rw [sum_insert (by simpa using hjk : j ∉ ({k} : Finset ι)),sum_singleton]
  exact hb

theorem small_comparison (hc : Scheme c (Nat.card G))
    (list : ∀ A : Subgroup G, A ≠ ⊤ → A.index ∈ L)
    (hc' : ∀ a ∈ L, ∀ b ∈ L, f a ∣ f b → Implies c b a)
    (ht : smallTable (Nat.card G) L f) : Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  intro I T H g
  rw [reward_unit]
  change Valid c H g T
  by_cases hall : ∀ i ∈ T, H i ≠ ⊤
  swap
  · push Not at hall
    obtain ⟨i,hi,he⟩ := hall
    refine (Valid.single hc H g i).include (singleton_subset_iff.mpr hi) ?_
    intro j _
    refine ⟨i,mem_singleton_self _,?_⟩
    rw [he,Subgroup.index_top]
    exact fun x => pass_dvd (by decide) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (one_dvd _) x
  have hL : ∀ i ∈ T, (H i).index ∈ L := fun i h => list _ (hall i h)
  clear hall
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let d := fun i => (H i).index
    by_cases h : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ f (d i) ∣ f (d j)
    · obtain ⟨i,hi,j,hj,hij,h⟩ := h
      have hh := ih (T.erase j) (erase_ssubset hj) (fun k hk => hL k (mem_of_mem_erase hk))
      refine hh.include (erase_subset _ _) ?_
      intro k hk
      by_cases he : k = j
      · subst k
        exact ⟨i,mem_erase.mpr ⟨hij,hi⟩,hc' _ (hL i hi) _ (hL j hj) h⟩
      exact ⟨k,mem_erase.mpr ⟨he,hk⟩,fun _ => id⟩
    push Not at h
    have sep (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) (hne : i ≠ j) : apart f (d i) (d j) :=
      ⟨h i hi j hj hne,h j hj i hi hne.symm⟩
    rcases T.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simp [Valid,h0,density,avg_const,flag]
    by_cases h1 : T ⊆ {i}
    · rw [Subset.antisymm h1 (singleton_subset_iff.mpr hi)]
      exact Valid.single hc _ _ _
    obtain ⟨j,hj,hji⟩ := not_subset.mp h1
    rw [mem_singleton] at hji
    by_cases h2 : T ⊆ {i,j}
    · rw [Subset.antisymm h2 (insert_subset hi (singleton_subset_iff.mpr hj))]
      exact Valid.pair hc _ _ _ _
    obtain ⟨k,hk,hk'⟩ := not_subset.mp h2
    simp only [mem_insert,mem_singleton,not_or] at hk'
    obtain ⟨small,rule⟩ := ht _ (hL i hi) _ (hL j hj) (sep i hi j hj (Ne.symm hji))
      _ (hL k hk) (sep i hi k hk (Ne.symm hk'.1)) (sep j hj k hk (Ne.symm hk'.2))
    have he : T = {i,j,k} := by
      refine Subset.antisymm ?_ (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
      intro m hm
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact small _ (hL m hm) (sep i hi m hm (Ne.symm hn.1)) (sep j hj m hm (Ne.symm hn.2.1))
        (sep k hk m hm (Ne.symm hn.2.2))
    rw [he]
    rcases rule with r | r | r
    · exact from_drop hc H g (Ne.symm hk'.2) (hL j hj) (hL k hk) (hL i hi) hc' r
    · rw [insert_comm]
      exact from_drop hc H g (Ne.symm hk'.1) (hL i hi) (hL k hk) (hL j hj) hc' r
    rw [show ({i,j,k} : Finset I) = {k,i,j} by ext; simp;tauto]
    exact from_drop hc H g (Ne.symm hji) (hL i hi) (hL j hj) (hL k hk) hc' r

end HerzogSchonheim.Exponents
