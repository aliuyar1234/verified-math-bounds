module

public import HerzogSchonheim.Drop2520
import all HerzogSchonheim.FiberBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reduction of the seven-letter comparison to the integer union bounds -/

public section
namespace HerzogSchonheim.Exponents.Alt7
open Finset
open scoped Classical Pointwise
universe v

theorem certificate_down {l t : List ℕ} (ht : t ∈ chains l) {u : List ℕ} (hu : u.Sublist t) :
    u ∈ chains l := by
  induction l generalizing t u with
  | nil =>
    simp [chains] at ht
    subst t
    simp at hu
    simp [hu,chains]
  | cons i l ih =>
    rw [chains] at ht ⊢
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (ih h hu)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨ht,hc⟩ := List.mem_filter.mp ha
    cases hu with
    | cons _ hs => exact List.mem_append_left _ (ih ht hs)
    | cons_cons _ hs =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih ht hs,
        decide_eq_true (fun j hj => of_decide_eq_true hc j (hs.subset hj))⟩,rfl⟩)

theorem chain_nodup {l t : List ℕ} (ht : t ∈ chains l) : t.Nodup := by
  induction l generalizing t with
  | nil => simp [chains] at ht;subst t;exact .nil
  | cons i l ih =>
    rw [chains] at ht
    rcases List.mem_append.mp ht with h | h
    · exact ih h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨ht,hc⟩ := List.mem_filter.mp ha
    exact List.nodup_cons.mpr ⟨fun h => (of_decide_eq_true hc i h).1 rfl,ih ht⟩

theorem sufficient (hr : ∀ l ∈ chains orders, ∃ z, replay l z)
    (hm : ∀ z ∈ manual, ∀ F : ℕ → Piece Alt7, (∀ a ∈ z.1, (F a).size = a) →
      z.2 ≤ (pile F z.1).ncard)
    (l : List ℕ) (hl : l ∈ chains orders) : tested l ∧ Bound l := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    obtain ⟨⟨a,c⟩,ht,hc⟩ := hr _ hl
    refine ⟨ht,?_⟩
    change (if a = 0 then l = [] ∨ (l,c) ∈ manual ∧ target l ≤ c else CanDrop l a c) at hc
    split at hc
    · rcases hc with rfl | ⟨ha,hc⟩
      · intro F _
        exact le_trans (b := 0) (by decide +kernel) (Nat.cast_nonneg _)
      intro F hF
      exact hc.trans (Nat.cast_le.mpr (hm (l,c) ha F hF))
    refine hc.bound (ih _ ?_ _ (certificate_down hl (List.erase_sublist (a := a))) rfl).2
    rw [← h,List.length_erase_of_mem hc.1]
    have := List.length_pos_of_mem hc.1
    omega

variable {I : Type v} {T : Finset I} {H : I → Subgroup Alt7} {g : I → Alt7} {n : ℕ}

private theorem from_pile {l : List ℕ} (h : Bound l)
    (hl : l.toFinset = T.image fun i => Nat.card (H i)) :
    target l ≤ ((covered H g T).ncard:ℚ) := by
  have hh (a : ℕ) (ha : a ∈ l) : ∃ i ∈ T, Nat.card (H i) = a :=
    mem_image.mp (show a ∈ T.image (fun i => Nat.card (H i)) by
      rw [← hl];exact List.mem_toFinset.mpr ha)
  let F (a : ℕ) : Piece Alt7 := if h' : a ∈ l then pieces H g (hh a h').choose else ⟨⊥,1⟩
  have hf (a : ℕ) (ha : a ∈ l) : (F a).size = a := by
    rw [show F a = _ from dite_eq_left ha]
    exact (hh a ha).choose_spec.2
  refine (h F hf).trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_))
  rintro x ⟨a,ha,hx⟩
  rw [show F a = _ from dite_eq_left ha] at hx
  exact ⟨_,(hh a ha).choose_spec.1,hx⟩

private theorem price_le (H : I → Subgroup Alt7) (T : Finset I) (c : Box) :
    reward c T (fun i => (H i).index) (fun i => fee (H i)) ≤
      2/3 * density c T (fun i => (H i).index) +
      1/3 * density c (T.filter fun i => Nat.card (H i) ≠ 5) (fun i => (H i).index) := by
  rw [reward,density,density,← avg_scale,← avg_scale,← avg_add]
  apply avg_mono
  intro x
  have hl (P : Prop) : 0 ≤ flag P := by by_cases h : P <;> simp [h,flag]
  refine pay_le (add_nonneg (mul_nonneg (by norm_num) (hl _)) (mul_nonneg (by norm_num) (hl _))) ?_
  intro i hi hx
  rw [show flag (∃ j ∈ T, Pass c (H j).index x) = 1 from ite_eq_left ⟨i,hi,hx⟩]
  unfold fee
  split
  · rw [mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (hl _))
  next h =>
    rw [show flag (∃ j ∈ T.filter (fun i => Nat.card (H i) ≠ 5), Pass c (H j).index x) = 1 from
      ite_eq_left ⟨i,mem_filter.mpr ⟨hi,h⟩,hx⟩]
    norm_num

theorem comparison (hn : 0 < n) (hp : 5040 ∣ n)
    (hcert : ∀ l ∈ chains orders, tested l ∧ Bound l) :
    Comparison.{0,v} (psi n) fee := by
  intro I T H g
  let d (i : I) := Nat.card (H i)
  by_cases hall : ∀ i ∈ T, H i ≠ ⊤
  swap
  · push Not at hall
    obtain ⟨i,hi,he⟩ := hall
    have hu : ∀ x : Alt7, flag (∃ j ∈ T, x ∈ g j • (H j : Set Alt7)) = 1 := by
      intro x
      exact ite_eq_left ⟨i,hi,by rw [he,mem_leftCoset_iff];trivial⟩
    simp_rw [hu,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← avg_const (psi n) (1:ℚ)]
    apply avg_mono
    intro x
    exact pay_le zero_le_one fun j _ _ => by unfold fee;split <;> norm_num
  have hl (i : I) (hi : i ∈ T) : d i ∈ orders := order_list (hall i hi)
  clear hall
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ tag (d j) ∣ tag (d i) ∧ fee (H j) ≤ fee (H i)
    · obtain ⟨i,hi,j,hj,hne,h,hf⟩ := h
      have hh := ih (T.erase j) (erase_ssubset hj) (fun k hk => hl k (mem_of_mem_erase hk))
      refine le_trans ?_ (hh.trans ?_)
      · refine mul_le_mul_of_nonneg_left (avg_mono ?_) (Nat.cast_nonneg _)
        intro x
        refine pay_le pay_nn ?_
        intro k hk hx
        by_cases e : k = j
        · subst k
          have him := implies (hl j hj) (hl i hi) h n
          unfold d at him
          rw [size_degree,size_degree] at him
          exact hf.trans (le_pay (mem_erase.mpr ⟨hne,hi⟩) (him x hx))
        exact le_pay (mem_erase.mpr ⟨e,hk⟩) hx
      apply sum_le_sum
      intro x _
      exact flag_mono (by rintro ⟨k,hk,hx⟩;exact ⟨k,mem_of_mem_erase hk,hx⟩)
    push Not at h
    obtain ⟨l,ht,he⟩ := chain_sub (l := orders) (S := T.image d)
      (by rintro a ha;obtain ⟨i,hi,rfl⟩ := mem_image.mp ha;exact hl i hi)
      (by
        intro a ha b hb he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        refine ⟨he,?_⟩
        by_cases h1 : d i = 5
        · exact .inl h1
        by_cases h2 : d j = 5
        · exact .inr (.inl h2)
        have hne : i ≠ j := fun e => he (congrArg d e)
        have hf : fee (H j) = fee (H i) := by
          unfold d at h1 h2
          simp only [fee,ite_eq_right h1,ite_eq_right h2]
        exact .inr (.inr ⟨fun hd => (h j hj i hi hne.symm hd).not_ge hf.ge,
          fun hd => (h i hi j hj hne hd).not_ge hf.le⟩))
    obtain ⟨⟨h1,h2⟩,hv⟩ := hcert l ht
    have hq := volume_psi hn hp (H := H) l he h1
    have hl' : (l.erase 5).toFinset = (T.filter (fun i => d i ≠ 5)).image d := by
      ext a
      rw [List.mem_toFinset,(chain_nodup ht).mem_erase_iff]
      have hh : a ∈ l ↔ ∃ j ∈ T, d j = a := by rw [← List.mem_toFinset,he,mem_image]
      simp only [hh,mem_image,mem_filter]
      constructor
      · rintro ⟨ha,j,hj,rfl⟩;exact ⟨j,⟨hj,ha⟩,rfl⟩
      rintro ⟨j,⟨hj,ha⟩,rfl⟩;exact ⟨ha,j,hj,rfl⟩
    have hq' := volume_psi hn hp (H := H) (l.erase 5) hl' h2
    have hh := from_pile (g := g) (H := H) hv he
    have hc : (covered H g T).ncard =
        (univ.filter fun x => ∃ i ∈ T, x ∈ g i • (H i : Set Alt7)).card :=
      count_pred (fun x => ∃ i ∈ T, x ∈ g i • (H i : Set Alt7))
    rw [hc,← sum_boole] at hh
    unfold target at hh
    refine (mul_le_mul_of_nonneg_left (price_le H T (psi n)) (Nat.cast_nonneg _)).trans ?_
    unfold d at hq'
    have hh' : (2 * volume l + volume (l.erase 5)) / 3 ≤
        ∑ x : Alt7, flag (∃ i ∈ T, x ∈ g i • (H i : Set Alt7)) := by
      refine hh.trans (sum_le_sum ?_)
      intro x _
      unfold flag
      split_ifs <;> exact le_rfl
    linarith only [hh',hq,hq']

end HerzogSchonheim.Exponents.Alt7
