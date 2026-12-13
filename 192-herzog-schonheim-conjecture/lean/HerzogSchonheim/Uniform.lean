module

public import HerzogSchonheim.WeightedBase
public import HerzogSchonheim.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Evaluation of ordinary exponent probabilities by finite residue counts -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {ι : Type*} {S : Finset ι} {d : ι → ℕ} {n : ℕ} {c : Box}

def PreservesLcm (c : Box) : Prop :=
  ∀ t ∈ c, ∀ a b, 0 < a → 0 < b → t.level (a.lcm b) = max (t.level a) (t.level b)

theorem PreservesLcm.pass (hc : PreservesLcm c) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : Point) :
    Pass c (a.lcm b) x ↔ Pass c a x ∧ Pass c b x := by
  induction c generalizing x with
  | nil => simp [Pass]
  | cons t c ih =>
    cases x with
    | nil => simp [Pass]
    | cons j x =>
      have h : PreservesLcm c := fun u hu => hc u (List.mem_cons_of_mem _ hu)
      simp only [Pass,hc t List.mem_cons_self _ _ ha hb,max_le_iff,ih h,and_assoc,and_left_comm,and_comm]

private theorem density_add (hc : Scheme c n) (hl : PreservesLcm c) (hn : 0 < n)
    (hd : ∀ i ∈ S, d i ∣ n) (i : ι) (hi : d i ∣ n) :
    density c (insert i S) d + density c S (fun j => (d i).lcm (d j)) =
      (d i:ℚ)⁻¹ + density c S d := by
  have he (x : Point) :
      flag (∃ j ∈ insert i S, Pass c (d j) x) +
        flag (∃ j ∈ S, Pass c ((d i).lcm (d j)) x) =
        flag (Pass c (d i) x) + flag (∃ j ∈ S, Pass c (d j) x) := by
    have hu : (∃ j ∈ S, Pass c ((d i).lcm (d j)) x) ↔
        Pass c (d i) x ∧ ∃ j ∈ S, Pass c (d j) x := by
      constructor
      · rintro ⟨j,hj,h⟩
        obtain ⟨h1,h2⟩ := (hl.pass (Nat.pos_of_dvd_of_pos hi hn)
          (Nat.pos_of_dvd_of_pos (hd j hj) hn) x).mp h
        exact ⟨h1,j,hj,h2⟩
      rintro ⟨h1,j,hj,h2⟩
      exact ⟨j,hj,(hl.pass (Nat.pos_of_dvd_of_pos hi hn)
        (Nat.pos_of_dvd_of_pos (hd j hj) hn) x).mpr ⟨h1,h2⟩⟩
    rw [hu,exists_mem_insert]
    by_cases h : Pass c (d i) x <;> by_cases k : ∃ j ∈ S, Pass c (d j) x <;> simp [flag,h,k]
  have h := congrArg (avg c) (funext he)
  rw [avg_add,avg_add,prob_pass (hc.2 _ hi).1,(hc.2 _ hi).2] at h
  exact h

private theorem cost_add_index (hn : 0 < n) (i : ι) (hi : d i ∣ n) :
    cost n ((insert i S).image d) + cost n (S.image fun j => (d i).lcm (d j)) =
      (d i:ℚ)⁻¹ + cost n (S.image d) := by
  have he : hits (n^2) ((insert i S).image d) = hits (n^2) {d i} ∪ hits (n^2) (S.image d) := by
    ext x
    simp [mem_hits]
    grind
  have hf : hits (n^2) (S.image fun j => (d i).lcm (d j)) =
      hits (n^2) {d i} ∩ hits (n^2) (S.image d) := by
    ext x
    simp only [mem_hits,mem_inter,mem_image,mem_singleton]
    constructor
    · rintro ⟨hx,_,⟨j,hj,rfl⟩,hl⟩
      exact ⟨⟨hx,_,rfl,(Nat.dvd_lcm_left _ _).trans hl⟩,
        hx,_,⟨j,hj,rfl⟩,(Nat.dvd_lcm_right _ _).trans hl⟩
    rintro ⟨⟨hx,_,rfl,h1⟩,_,_,⟨j,hj,rfl⟩,h2⟩
    exact ⟨hx,_,⟨j,hj,rfl⟩,Nat.lcm_dvd h1 h2⟩
  rw [← cost_one hn hi]
  unfold cost
  rw [he,hf,← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,card_union_add_card_inter]

theorem uniform (hc : Scheme c n) (hl : PreservesLcm c) (hn : 0 < n)
    (hd : ∀ i ∈ S, d i ∣ n) : density c S d = cost n (S.image d) := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp [density,avg_const,flag,cost,hits]
  | @insert i S _ ih =>
    have h := hd i (mem_insert_self _ _)
    have h' (j : ι) (hj : j ∈ S) := hd j (mem_insert_of_mem hj)
    have he := density_add hc hl hn h' i h
    rw [ih h',ih (d := fun j => (d i).lcm (d j)) (fun j hj => Nat.lcm_dvd h (h' j hj))] at he
    exact add_right_cancel (he.trans (cost_add_index (S := S) hn i h).symm)

end HerzogSchonheim.Exponents
