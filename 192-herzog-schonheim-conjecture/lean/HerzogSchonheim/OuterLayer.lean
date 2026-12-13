module

public import HerzogSchonheim.DistantEight
import all HerzogSchonheim.DistantDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The additional divisibility condition on the layer containing the fifth prime -/

public section
namespace HerzogSchonheim.Exponents
open Finset Subgroup
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]
    {H : ι → Subgroup G} {g : ι → G} {n p : ℕ}

private theorem big_cost {D : Finset ℕ}
    (hn : 0 < n) (hpad : 210^8 ∣ n) (hr : 113/500 ≤ rate n)
    (hd : ∀ d ∈ D, d ∣ n ∧ 89 ≤ d) :
    density (theta n) D id ≤ 111/1000 := by
  let E : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,12,14,15,16,18,20,21,24,25,27,28,30,32,35,36,40,42,
    45,48,49,50,54,56,60,63,64,70,72,75,80,81,84}
  have he : ∀ e ∈ E, e ∣ 210^8 ∧ 0 < e ∧ e < 89 := by unfold E;decide +kernel
  have hh := cost_add hn (D := D) (E := E) (fun d h => (hd d h).1)
    (fun e h => (he e h).1.trans hpad) (fun e h d h' hde =>
      (he e h).2.2.not_ge ((hd d h').2.trans (Nat.le_of_dvd (he e h).2.1 hde)))
  have ht := hh.trans (cost_cover n (E := {1}) (fun d _ => ⟨_,mem_singleton_self _,one_dvd d⟩))
  rw [cost_one hn (one_dvd _),Nat.cast_one,inv_one] at ht
  have hc := theta_le_cost (d := id) (S := D) hn ((by decide : 10 ∣ 210^8).trans hpad)
    (fun d h => (hd _ h).1)
  rw [image_id] at hc
  have hsum : 889/1000 ≤ (113/500:ℚ) * ∑ e ∈ E, (e:ℚ)⁻¹ := by unfold E;decide +kernel
  linarith only [ht,hc,hsum,mul_le_mul_of_nonneg_right hr
    (show 0 ≤ ∑ e ∈ E, (e:ℚ)⁻¹ from sum_nonneg fun _ _ => by positivity)]

omit [Finite G] in
theorem distant_big (hn : 0 < n) (hpad : 210^8 ∣ n) (hdiv : Nat.card G ∣ n)
    (hr : 113/500 ≤ rate n) (h : ∀ i, 89 ≤ (H i).index) : DistantPrice n H := by
  have hu (S : Finset ι) := big_cost (D := indices H S) hn hpad hr (by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨(H i).index_dvd_card.trans hdiv,h i⟩)
  let Z := univ.filter (fun i => Mark (H i))
  have hβ : 0 ≤ mass H Z := sum_nonneg fun _ _ => by positivity
  have hm : density (theta n) (indices H Z) id ≤ 1/14 := by
    let D := indices H Z
    let E : Finset ℕ := {7,14,21,28,35,42,49,56,63,70,84}
    have hd (d : ℕ) (hd : d ∈ D) : d ∣ n ∧ 7 ∣ d ∧ 89 ≤ d := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact ⟨(H i).index_dvd_card.trans hdiv,(mem_filter.mp hi).2.dvd,h i⟩
    have he : ∀ e ∈ E, e ∣ 210^8 ∧ 7 ∣ e ∧ 0 < e ∧ e < 89 := by unfold E;decide
    have hh := cost_add hn (D := D) (E := E) (fun d h => (hd d h).1)
      (fun e h => (he e h).1.trans hpad) (fun e h d h' hde =>
        (he e h).2.2.2.not_ge ((hd d h').2.2.trans (Nat.le_of_dvd (he e h).2.2.1 hde)))
    have ht := hh.trans (cost_cover n (E := {7}) (fun d h => ⟨_,mem_singleton_self _,
      (mem_union.mp h).elim (fun h => (hd _ h).2.1) (fun h => (he _ h).2.1)⟩))
    rw [cost_one hn ((by decide : 7 ∣ 210^8).trans hpad)] at ht
    have hc := theta_le_cost (d := id) (S := D) hn ((by decide : 10 ∣ 210^8).trans hpad)
      (fun d h => (hd _ h).1)
    rw [image_id] at hc
    have hsum : 1/14 ≤ (113/500:ℚ) * ∑ e ∈ E, (e:ℚ)⁻¹ := by unfold E;decide +kernel
    norm_num at ht
    change density (theta n) D id ≤ _
    linarith only [ht,hc,hsum,mul_le_mul_of_nonneg_right hr
      (show 0 ≤ ∑ e ∈ E, (e:ℚ)⁻¹ from sum_nonneg fun _ _ => by positivity)]
  unfold DistantPrice
  dsimp only
  linarith only [hu univ,hm,hr,hβ,mul_le_mul_of_nonneg_right hr hβ]

omit [Fintype ι] in
theorem outer_layer (P : IsPartition H g) (ht : ∀ i, H i ≠ ⊤)
    (hG : ∀ A : Subgroup G, A ≠ ⊤ → 7 ≤ A.index)
    (hn : 0 < n) (hpad : 210^8 ∣ n) (hdiv : Nat.card G ∣ n)
    (hp : p.Prime) (hl : 89 ≤ p) (hpn : p ∣ n)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = p)
    {i : ι} (hi : (H i).index < 89)
    (S : Finset ι) {U : Finset ℕ} (h : ∀ j ∈ S, (H j).index ∈ U ∨ p ∣ (H j).index) :
    density (theta n) (indices H S) id ≤ density (theta n) U id + (p:ℚ)⁻¹ * (17/42) := by
  let M := [7,8,9,10,12,15,25]
  have hM : ∀ a ∈ M, a ∣ 210^8 := by unfold M;decide
  have hc := (theta_scheme hn ((by decide : 10 ∣ 210^8).trans hpad)).1
  have hcp : p.Coprime (210^8) := (hp.coprime_iff_not_dvd.mpr
    (fun h => by
      rcases hp.dvd_mul.mp (show p ∣ 30 * 7 from h) with h | h <;>
        have := Nat.le_of_dvd (by decide) h <;> omega)).pow_right _
  have hf (a : ℕ) (h : a ∈ M.toFinset) : a*p ∣ n :=
    (hcp.symm.coprime_dvd_left (hM _ (List.mem_toFinset.mp h))).mul_dvd_of_dvd_of_dvd
      ((hM _ (List.mem_toFinset.mp h)).trans hpad) hpn
  have hshift : density (theta n) M.toFinset (fun a => a*p) = (p:ℚ)⁻¹ * (17/42) := by
    have hu := hc.2 _ hpn
    have he := density_shift (theta n) M.toFinset id hp.pos (fun i hi =>
      ⟨Nat.pos_of_dvd_of_pos (hM i (List.mem_toFinset.mp hi)) (by decide),(hc.2 _ (hf i hi)).1⟩) hu.1
    have ht : checkList M 1 = true ∧ valueList M 1 = 17/42 := by unfold M;decide +kernel
    rw [hu.2,theta_table hc M (fun a ha => (hM _ ha).trans hpad) ht.1,ht.2] at he
    exact he
  rw [← hshift,density,density,density,← avg_add]
  apply avg_mono
  intro x
  have hu : (∃ i ∈ indices H S, Pass (theta n) (id i) x) →
      (∃ i ∈ U, Pass (theta n) (id i) x) ∨ ∃ a ∈ M.toFinset, Pass (theta n) (a*p) x := by
    rintro ⟨d,hd,hx⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    rcases h j hj with hv | hv
    · exact .inl ⟨_,hv,hx⟩
    have hij : i ≠ j := by
      intro e
      subst j
      have := Nat.le_of_dvd (by have := hG _ (ht i);omega) hv
      omega
    let B := H j ⊔ (H i).normalCore
    have hB : B ≠ ⊤ := by
      have hd' := project_disjoint (P.disjoint hij)
      intro he
      exact Set.disjoint_left.mp hd' (mem_own H g i)
        (by change g i ∈ g j • (B : Set G);rw [he,mem_leftCoset_iff];trivial)
    have hBp : ¬p ∣ B.index := fun h =>
      hi.not_ge ((show 89 ≤ p by omega).trans (hp.dvd_factorial.mp
        (h.trans ((index_dvd_of_le le_sup_right).trans (H i).index_normalCore_dvd_factorial_index))))
    have he : ∃ a ∈ M, a ∣ B.index := by
      by_cases h7 : 7 ∣ B.index
      · exact ⟨7,by unfold M;decide,h7⟩
      have hs : Smooth235 B.index := by
        intro q hp hd
        have h1 := hq q hp (hd.trans (B.index_dvd_card.trans hdiv))
        have h2 : q ≠ 7 := fun e => h7 (e ▸ hd)
        have h3 : q ≠ p := fun e => hBp (e ▸ hd)
        omega
      obtain ⟨a,ha,hh⟩ := hs.high (by have := hG B hB;omega)
      exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
    obtain ⟨a,ha,ha'⟩ := he
    have ha'': a*p ∣ (H j).index := (hcp.symm.coprime_dvd_left (hM a ha)).mul_dvd_of_dvd_of_dvd
      (ha'.trans (index_dvd_of_le le_sup_left)) hv
    exact .inr ⟨a,List.mem_toFinset.mpr ha,pass_dvd
      (Nat.pos_of_dvd_of_pos (hf a (List.mem_toFinset.mpr ha)) hn)
      (Nat.pos_of_dvd_of_pos ((H j).index_dvd_card.trans hdiv) hn) ha'' x hx⟩
  refine (flag_mono hu).trans ?_
  generalize (∃ i ∈ U, Pass (theta n) (id i) x) = H
  generalize (∃ a ∈ M.toFinset, Pass (theta n) (a*p) x) = K
  by_cases h : H <;> by_cases k : K <;> simp [h,k,flag]

end HerzogSchonheim.Exponents
