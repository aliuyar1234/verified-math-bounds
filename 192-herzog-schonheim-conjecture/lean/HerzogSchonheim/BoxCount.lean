module

public import HerzogSchonheim.ShortCover
import all HerzogSchonheim.DensityShift
import Mathlib.Tactic.Linarith

/-! # Evaluating an arithmetic union by conditioning successively on its coordinates -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table
open Theta Finset
open scoped Classical

def height : List Point → ℕ
  | [] => 0
  | v::l => max (v.headD 0) (height l)

def cut (j : ℕ) (l : List Point) : List Point :=
  (l.filter (fun v => decide (v.headD 0 ≤ j))).map List.tail

def tally : List ℚ → List Point → ℚ
  | [], l => if l.isEmpty then 0 else 1
  | r::rs, l => if l.isEmpty then 0 else
      geometric r (height l) fun j => tally rs (cut j l)

theorem geo_le {r : ℚ} (hr : 0 < r) (hu : r < 1) {m n : ℕ} (hm : m ≤ n)
    (F : ℕ → ℚ) (hf : Monotone F) : geometric r m F ≤ geometric r n F := by
  induction m generalizing n F with
  | zero =>
    exact (geo_const r n (F 0)).symm.le.trans (geo_mono hr hu (fun j => hf (Nat.zero_le j)))
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [geometric,geometric]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (ih (by omega) _ (fun j k h => hf (Nat.succ_le_succ h))) hr.le)

theorem head_le {v : Point} {l : List Point} (h : v ∈ l) : v.headD 0 ≤ height l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [height]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem tally_upper (c : Box) (l : List ℕ) :
    density c l.toFinset id ≤ tally (c.map Axis.r) (l.map (code c)) := by
  induction c generalizing l with
  | nil =>
    cases l with
    | nil => simp [density,avg,flag,tally]
    | cons a l => simp [density,avg,Pass,tally,flag]
  | cons a c ih =>
    cases l with
    | nil => simp [density,flag,avg_const,tally]
    | cons d l =>
      let L := d::l
      let S (j : ℕ) := L.filter (fun i => decide (a.level i ≤ j))
      let F (j : ℕ) := density c (S j).toFinset id
      let b := height (L.map (code (a::c)))
      have ht : density (a::c) L.toFinset id = geometric a.r a.cap F := by
        simp only [density,avg,F,S,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,id_eq,
          Pass,and_assoc]
      have hF : Monotone F := by
        intro j k hj
        apply avg_mono
        intro x
        apply flag_mono
        simp only [S,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact fun ⟨i,⟨hi,hl⟩,hx⟩ => ⟨i,⟨hi,hl.trans hj⟩,hx⟩
      have hh (j : ℕ) (hj : b ≤ j) : S j = L := by
        apply List.filter_eq_self.mpr
        intro i hi
        have he : a.level i ≤ b := head_le (List.mem_map_of_mem (f := code (a::c)) hi)
        exact decide_eq_true (he.trans hj)
      have he : geometric a.r a.cap F ≤ geometric a.r b F := by
        rcases le_total a.cap b with h|h
        · exact geo_le a.pos a.lt h F hF
        exact (cap_eq h F (fun j hj => by unfold F;rw [hh j hj,hh b le_rfl])).symm.le
      change density (a::c) L.toFinset id ≤ geometric a.r b
        (fun j => tally (c.map Axis.r) (cut j (L.map (code (a::c)))))
      rw [ht]
      refine he.trans (geo_mono a.pos a.lt ?_)
      intro j
      have hcut : cut j (L.map (code (a::c))) = (S j).map (code c) := by
        rw [cut,List.filter_map,List.map_map]
        rfl
      rw [hcut]
      exact ih _

end HerzogSchonheim.Exponents.Table

