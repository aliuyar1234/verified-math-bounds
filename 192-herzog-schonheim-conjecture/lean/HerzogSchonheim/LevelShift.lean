module

public import HerzogSchonheim.ShortCover
public import HerzogSchonheim.WeightedFinish
import Mathlib.Tactic.Positivity

/-! # Removing a common power of 504 and a further factor from the binary action -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {n p s : ℕ} {ι : Type*} {S : Finset ι} {a b d : ι → ℕ}

theorem split_le {c : Box} (hf : ∀ i ∈ S, 0 < a i ∧ 0 < b i ∧ Fits c (a i*b i)) :
    density c S (fun i => a i * b i) ≤ density c S a * density c S b := by
  refine (split_product c hf).trans ?_
  have hh (x y : Point) :
      flag (∃ i ∈ S, Pass c (a i) x ∧ Pass c (b i) y) ≤
      flag (∃ i ∈ S, Pass c (a i) x) * flag (∃ i ∈ S, Pass c (b i) y) := by
    rw [← flag_and]
    exact flag_mono (by rintro ⟨i,hi,hu,hv⟩;exact ⟨⟨i,hi,hu⟩,⟨i,hi,hv⟩⟩)
  refine (avg_mono fun x => avg_mono fun y => hh x y).trans_eq ?_
  simp_rw [avg_scale,mul_comm (flag _),avg_scale]
  exact mul_comm _ _

noncomputable def saving (e : Prop) : ℚ := open scoped Classical in if e then 5/28 else 1

theorem saving_pos (e : Prop) : 0 < saving e := by unfold saving;split <;> norm_num

theorem Last.level (h : Last n p) (e : Prop)
    (hd : ∀ i ∈ S, d i ∣ n) (ha : ∀ i ∈ S, 8 ≤ a i)
    (hb : ∀ i ∈ S, 0 < b i) (he : ∀ i ∈ S, e → 8 ∣ b i ∨ 14 ∣ b i)
    (hm : ∀ i ∈ S, (a i * b i) * 504^s ∣ d i) :
    density (theta n) S d ≤ ((1/504:ℚ)^s) * (21/10 * rate n * saving e) := by
  have hr := h.rate_pos
  rcases S.eq_empty_or_nonempty with h0 | ⟨j,hj⟩
  · have := saving_pos e
    simp [h0,density,flag,avg_const]
    positivity
  have hu (i : ι) (hi : i ∈ S) : a i*b i * 504^s ∣ n := (hm i hi).trans (hd i hi)
  have hc : 504^s ∣ n := (dvd_mul_left _ _).trans (hu j hj)
  have hf (i : ι) (hi : i ∈ S) : 0 < a i*b i ∧ Fits (theta n) (a i*b i * 504^s) :=
    ⟨Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 8) (ha i hi)) (hb i hi),(h.th.2 _ (hu i hi)).1⟩
  have hv : density (theta n) S d ≤ density (theta n) S (fun i => a i*b i * 504^s) := by
    apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨i,hi,hx⟩
    exact ⟨i,hi,pass_dvd (Nat.pos_of_dvd_of_pos (hu i hi) h.pos)
      (Nat.pos_of_dvd_of_pos (hd i hi) h.pos) (hm i hi) x hx⟩
  have hp := h.th.2 _ hc
  rw [density_shift (theta n) S (fun i => a i*b i) (by positivity : 0 < 504^s) hf hp.1,
    hp.2,Nat.cast_pow,← inv_pow,← one_div] at hv
  norm_num only [Nat.cast_ofNat] at hv
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs (i : ι) (hi : i ∈ S) : a i*b i ∣ n := (dvd_mul_right _ _).trans (hu i hi)
  refine (split_le (c := theta n) (S := S) (a := a) (b := b) (fun i hi =>
    ⟨lt_of_lt_of_le (by decide : 0 < 8) (ha _ hi),hb _ hi,(h.th.2 _ (hs i hi)).1⟩)).trans
    (mul_le_mul ?_ ?_ ?_ (by positivity))
  · refine le_trans ?_ h.cost_above
    apply avg_mono
    intro x
    refine flag_mono ?_
    rintro ⟨i,hi,hx⟩
    obtain ⟨t,ht,hy⟩ := h.implies_above ((dvd_mul_right _ _).trans (hs _ hi)) (ha i hi)
    exact ⟨t,List.mem_toFinset.mpr ht,hy x hx⟩
  · by_cases he' : e
    · rw [saving,ite_eq_left he',← h.binary_cost]
      apply avg_mono
      intro x
      refine flag_mono ?_
      rintro ⟨i,hi,hx⟩
      rcases he _ hi he' with h8 | h14
      · exact ⟨8,by simp,pass_dvd (by decide : 0 < 8) (hb _ hi) h8 x hx⟩
      exact ⟨14,by simp,pass_dvd (by decide : 0 < 14) (hb _ hi) h14 x hx⟩
    rw [saving,ite_eq_right he',← avg_const (theta n) (1:ℚ)]
    apply avg_mono
    intro x
    unfold flag
    split <;> norm_num
  rw [← avg_const (theta n) (0:ℚ)]
  apply avg_mono
  intro x
  unfold flag
  split <;> norm_num

end HerzogSchonheim.Exponents

