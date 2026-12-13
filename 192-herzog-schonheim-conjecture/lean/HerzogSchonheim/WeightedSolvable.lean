module

public import HerzogSchonheim.WeightedQuotient
public import HerzogSchonheim.WeightedBase
public import Mathlib.GroupTheory.Solvable
import all HerzogSchonheim.SolvableLift

/-! # The unweighted comparison for solvable groups under either coordinate change -/

public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
universe u v
variable {c : Box} {G : Type u} [Group G] [Fintype G]

theorem Scheme.of_dvd {m n : ℕ} (h : Scheme c n) (hd : m ∣ n) : Scheme c m :=
  ⟨h.1,fun d he => h.2 d (he.trans hd)⟩

theorem solvable_comparison [Group.IsSolvable G] (hc : Scheme c (Nat.card G)) :
    Comparison.{u,v} c (fun _ : Subgroup G => 1) := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    by_cases h : Nat.card G = 1
    · apply chain_comparison hc
      intro A B _
      have ha := A.index_dvd_card
      rw [h,Nat.dvd_one] at ha
      rw [ha]
      exact one_dvd _
    have hh : (MonoidHom.id G).ker ≠ ⊤ := by
      intro he
      have hh := Subgroup.index_ker (MonoidHom.id G)
      rw [he,Subgroup.index_top,MonoidHom.range_eq_top_of_surjective _
        Function.surjective_id,Subgroup.card_top] at hh
      exact h hh.symm
    obtain ⟨N,hN,hp,_⟩ := solvable_step (MonoidHom.id G) hh
    let := Fintype.ofFinite N
    let := Fintype.ofFinite (G ⧸ N)
    have hlt : Nat.card N < Nat.card G := by
      conv_rhs => rw [← N.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    have hu : Comparison.{u,v} c (fun _ : Subgroup N => 1) :=
      ih _ (hlt.trans_eq he) (G := N) (hc.of_dvd N.card_subgroup_dvd_card) rfl
    have hv : Comparison.{u,v} c (fun _ : Subgroup (G ⧸ N) => 1) :=
      prime_comparison (hc.of_dvd N.index_dvd_card) hp
    have hw : Comparison.{u,v} c (fun _ : Subgroup G => 1*1) :=
      Comparison.series_step (fun _ => zero_le_one) (fun _ => zero_le_one) hc hu hv
    simp only [one_mul] at hw
    exact hw

end HerzogSchonheim.Exponents
