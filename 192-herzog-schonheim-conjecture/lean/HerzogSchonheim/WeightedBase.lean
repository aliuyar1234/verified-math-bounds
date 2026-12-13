module

public import HerzogSchonheim.WeightedSeries
import Mathlib.Tactic.Positivity

/-! # The initial cases for an exponent comparison -/

public section
namespace HerzogSchonheim.Exponents
open Finset Theta
open scoped Classical Pointwise
universe u v
variable {c : Box} {d e : ℕ}

theorem prob_pass (h : Fits c d) : avg c (fun x => flag (Pass c d x)) = wt c d := by
  induction c with
  | nil => simp [avg,Pass,flag,wt]
  | cons a c ih =>
    have ht : Fits c d := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have he : geometric a.r a.cap (fun j => flag (a.level d ≤ j)) = a.r ^ a.level d := by
      rw [← geometric_tail a.r a.cap _ (h a List.mem_cons_self).le]
      congr 1
      funext i
      by_cases hj : a.level d ≤ i <;> simp [flag,hj]
    simp only [avg,Pass,flag_and,avg_scale,ih ht]
    simp_rw [mul_comm (flag _),geo_scale,he]
    change wt c d * a.r ^ a.level d = a.r ^ a.level d * wt c d
    exact mul_comm _ _

theorem pass_dvd (hd : 0 < d) (he : 0 < e) (h : d ∣ e)
    (x : Point) (hu : Pass c e x) : Pass c d x := by
  obtain ⟨k,rfl⟩ := h
  have hk := Nat.pos_of_mul_pos_left he
  induction c generalizing x with
  | nil => trivial
  | cons a c ih =>
    cases x with
    | nil => exact False.elim hu
    | cons j x =>
      rw [Pass,a.add _ _ hd hk] at hu
      exact ⟨(Nat.le_add_right _ _).trans hu.1,ih x hu.2⟩

variable {G : Type u} [Group G] [Fintype G]

theorem single_coset (A : Subgroup G) (a : G) :
    (Nat.card G:ℚ) * (A.index:ℚ)⁻¹ = ∑ x : G, flag (x ∈ a • (A : Set G)) := by
  have he : Nat.card A = (univ.filter fun x => x ∈ a • (A : Set G)).card := by
    rw [← Nat.card_congr (Subgroup.leftCosetEquivSubgroup a (s := A)),Nat.card_eq_fintype_card]
    exact Fintype.card_subtype (fun x => x ∈ a • (A : Set G))
  rw [inv_index_eq,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),he]
  simpa only [flag] using (sum_boole (R := ℚ) (fun x => x ∈ a • (A : Set G)) univ).symm

theorem chain_comparison (hc : Scheme c (Nat.card G))
    (chain : ∀ U V : Subgroup G, U.index ≤ V.index → U.index ∣ V.index) :
    Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  intro I T U a
  rw [reward_unit,density]
  rcases T.eq_empty_or_nonempty with h0 | h0
  · simp [h0,flag,avg_const]
  obtain ⟨i,hi,hl⟩ := exists_min_image T (fun i => (U i).index) h0
  have he (x : Point) : (∃ j ∈ T, Pass c (U j).index x) ↔ Pass c (U i).index x := by
    refine ⟨?_,fun h => ⟨i,hi,h⟩⟩
    rintro ⟨j,hj,h⟩
    exact pass_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (chain _ _ (hl j hj)) _ h
  have hf := hc.2 _ (U i).index_dvd_card
  simp_rw [he,prob_pass hf.1,hf.2,single_coset (U i) (a i)]
  exact sum_le_sum fun _ _ => flag_mono fun h => ⟨i,hi,h⟩

theorem prime_comparison (hc : Scheme c (Nat.card G)) (hp : (Nat.card G).Prime) :
    Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  apply chain_comparison hc
  intro U V h
  rcases (Nat.dvd_prime hp).mp U.index_dvd_card with h1 | h1
  · exact h1.symm ▸ one_dvd _
  rw [h1] at h ⊢
  exact dvd_of_eq (le_antisymm h (Nat.le_of_dvd Nat.card_pos V.index_dvd_card))

end HerzogSchonheim.Exponents
