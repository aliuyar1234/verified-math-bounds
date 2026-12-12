module

public import FEI.Cube
public import Mathlib.Combinatorics.SetFamily.LYM

/-! A rank count for pivotal points and all their strict supersets. -/
@[expose] public section
noncomputable section
namespace FEI
open Finset
open scoped Classical
variable {d : ℕ}

private def ranks (C : Finset (Finset (Fin d))) (r : ℕ) :=
  ((C.filter fun s => s.card = r).card : ℝ) / d.choose r

private theorem ranks_prefix (C : Finset (Finset (Fin d))) (k : ℕ) :
    ∑ j ∈ range k, ranks C j =
      ∑ s ∈ C with s.card < k, (d.choose s.card : ℝ)⁻¹ := by
  let L := C.filter fun s => s.card < k
  have hm : ∀ s ∈ L, s.card ∈ range k :=
    fun _ hs => mem_range.mpr (mem_filter.mp hs).2
  rw [← sum_fiberwise_of_maps_to' hm (fun j => (d.choose j : ℝ)⁻¹)]
  apply sum_congr rfl
  intro j hj
  have h : (L.filter fun s => s.card = j) = C.filter fun s => s.card = j := by
    ext s
    simp only [L, mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,he.symm ▸ mem_range.mp hj⟩,he⟩
  simp only [h, ranks, sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem ranks_card (C : Finset (Finset (Fin d))) :
    (C.card : ℝ) = ∑ j ∈ range (d+1), ((C.filter fun s => s.card = j).card : ℝ) := by
  have hm : ∀ s ∈ C, s.card ∈ range (d+1) := by
    intro s _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  have h := sum_card_fiberwise_eq_card_filter C (range (d+1)) Finset.card
  rw [filter_true_of_mem hm] at h
  exact_mod_cast h.symm

/-- Complete the pivotal sets below rank k by all k-sets outside B.
The additional sets cannot contain a pivotal set, so LYM applies. -/
private theorem rank_bound (C B : Finset (Finset (Fin d)))
    (hdis : Disjoint C B) (hup : ∀ s ∈ C, ∀ t, s ⊂ t → t ∈ B)
    {k : ℕ} (hk : k ≤ d) :
    (∑ j ∈ range k, ranks C j) * d.choose k ≤
      ((B.filter fun s => s.card = k).card : ℝ) := by
  let L := C.filter fun s => s.card < k
  let R := powersetCard k (univ : Finset (Fin d)) \ B
  have hr {s : Finset (Fin d)} (hs : s ∈ R) : s.card = k ∧ s ∉ B :=
    ⟨(mem_powersetCard.mp (mem_sdiff.mp hs).1).2,(mem_sdiff.mp hs).2⟩
  have hd : Disjoint L R := disjoint_left.mpr fun _ hl h =>
    (mem_filter.mp hl).2.ne (hr h).1
  have ha : IsAntichain (· ⊆ ·) (↑(L ∪ R) : Set (Finset (Fin d))) := by
    intro s hs t ht hn hs'
    have hst := ssubset_of_subset_of_ne hs' hn
    have hc := card_lt_card hst
    rcases mem_union.mp hs with hsl|hsr
    · have htb := hup s (mem_filter.mp hsl).1 t hst
      rcases mem_union.mp ht with htl|htr
      · exact disjoint_left.mp hdis (mem_filter.mp htl).1 htb
      · exact (hr htr).2 htb
    · rw [(hr hsr).1] at hc
      rcases mem_union.mp ht with htl|htr
      · exact (mem_filter.mp htl).2.not_ge hc.le
      · exact hc.ne (hr htr).1.symm
  have h := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) ha
  have he : (∑ s ∈ R, (d.choose s.card : ℝ)⁻¹) = (R.card : ℝ) / d.choose k := by
    calc
      _ = ∑ _s ∈ R, (d.choose k : ℝ)⁻¹ := sum_congr rfl fun s hs => by rw [(hr hs).1]
      _ = _ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rw [Fintype.card_fin,sum_union hd,he] at h
  have hi : powersetCard k (univ : Finset (Fin d)) ∩ B = B.filter fun s => s.card = k := by
    ext s
    simp [mem_powersetCard,and_comm]
  have hc := card_sdiff_add_card_inter (powersetCard k (univ : Finset (Fin d))) B
  rw [hi,card_powersetCard,card_univ,Fintype.card_fin] at hc
  have hc' : (R.card : ℝ) + ((B.filter fun s => s.card = k).card : ℝ) = d.choose k := by
    exact_mod_cast hc
  rw [ranks_prefix]
  have hp : (0:ℝ) < d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  unfold L at hh
  linarith only [hc',hh]

private theorem above_rank (j d : ℕ) :
    (∑ k ∈ range (d-j), (d.choose k : ℝ)) =
      ∑ k ∈ range (d+1), if j < k then (d.choose k : ℝ) else 0 := by
  rw [← sum_flip (n := d) (fun k => if j < k then (d.choose k : ℝ) else 0)]
  have he : (range (d+1)).filter (fun k => j < d-k) = range (d-j) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  rw [Nat.choose_symm (show k ≤ d by omega)]

private theorem rank_exchange (w : ℕ → ℝ) (d : ℕ) :
    (∑ j ∈ range (d+1), w j * (∑ k ∈ range (d-j), (d.choose k : ℝ))) =
      ∑ k ∈ range (d+1), (∑ j ∈ range k, w j) * d.choose k := by
  simp_rw [above_rank, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have he : (range (d+1)).filter (fun j => j < k) = range k := by
    have h := mem_range.mp hk
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_mul]

theorem sperner_masses (C B : Finset (Finset (Fin d)))
    (hdis : Disjoint C B) (hup : ∀ s ∈ C, ∀ t, s ⊂ t → t ∈ B) :
    ∃ w : ℕ → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j ∈ range (d+1), w j) ≤ 1 ∧
      (C.card:ℝ) = (∑ j ∈ range (d+1), w j * (d.choose j:ℝ)) ∧
      (∑ j ∈ range (d+1), w j * (∑ k ∈ range (d-j), (d.choose k:ℝ))) ≤ (B.card:ℝ) := by
  refine ⟨ranks C,fun _ => by unfold ranks; positivity,?_,?_,?_⟩
  · have ha : IsAntichain (· ⊆ ·) (C : Set (Finset (Fin d))) := by
      intro s hs t ht hn hs'
      exact disjoint_left.mp hdis ht (hup s hs t (ssubset_of_subset_of_ne hs' hn))
    have h := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) ha
    rw [Fintype.card_fin] at h
    have he : (C.filter fun s => s.card < d + 1) = C := by
      apply filter_true_of_mem
      intro s _
      exact Nat.lt_succ_of_le (by simpa using s.card_le_univ)
    rw [ranks_prefix,he]
    exact h
  · rw [ranks_card C]
    apply sum_congr rfl
    intro j hj
    have hp : (0:ℝ) < d.choose j :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [ranks,div_mul_cancel₀ _ hp.ne']
  · rw [rank_exchange,ranks_card B]
    exact sum_le_sum fun _ hk => rank_bound C B hdis hup (Nat.le_of_lt_succ (mem_range.mp hk))

end FEI

