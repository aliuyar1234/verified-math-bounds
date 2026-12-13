module

public import HerzogSchonheim.Geometric
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite level-set argument for weighted union comparisons -/

@[expose] public section
namespace HerzogSchonheim.Exponents
open Finset
open scoped Classical
variable {ι X Y : Type*}

structure Total (X : Type*) where
  eval : (X → ℚ) → ℚ
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ u f, eval (fun x => u * f x) = u * eval f

theorem Total.zero (A : Total X) : A.eval (fun _ => 0) = 0 := by
  simpa using A.scale 0 (fun _ => 0)

noncomputable def expectation (c : Box) : Total Point where
  eval := avg c
  mono := fun h => avg_mono h
  add := avg_add c
  scale := avg_scale c

noncomputable def pairTotal (A : Total X) (B : Total Y) : Total (X × Y) where
  eval := fun f => A.eval fun x => B.eval fun y => f (x,y)
  mono := fun h => A.mono fun x => B.mono fun y => h (x,y)
  add := by intro f g;simp_rw [B.add,A.add]
  scale := by intro u f;simp_rw [B.scale,A.scale]

noncomputable def count [Fintype X] : Total X where
  eval := fun f => ∑ x, f x
  mono := fun h => sum_le_sum fun x _ => h x
  add := fun _ _ => sum_add_distrib
  scale := fun _ _ => (mul_sum _ _ _).symm

noncomputable def pay (S : Finset ι) (w : ι → ℚ) (p : ι → Prop) : ℚ :=
  (insert 0 ((S.filter p).image w)).max' (insert_nonempty _ _)

variable {S : Finset ι} {w : ι → ℚ} {p : ι → Prop}

theorem pay_nn : 0 ≤ pay S w p := le_max' _ _ (mem_insert_self _ _)

theorem le_pay {i : ι} (hi : i ∈ S) (hp : p i) : w i ≤ pay S w p :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩,rfl⟩))

theorem pay_le {u : ℚ} (hu : 0 ≤ u) (h : ∀ i ∈ S, p i → w i ≤ u) : pay S w p ≤ u := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · exact hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact h i (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem pay_unit (S : Finset ι) (p : ι → Prop) :
    pay S (fun _ => 1) p = if ∃ i ∈ S, p i then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨i,hi,hp⟩ := h
    exact le_antisymm (pay_le zero_le_one fun _ _ _ => le_rfl) (le_pay hi hp)
  · rename_i h
    exact le_antisymm (pay_le le_rfl fun i hi hp => False.elim (h ⟨i,hi,hp⟩)) pay_nn

private theorem layer_left (t : ι → ℚ) (m : ℚ) (hm : 0 ≤ m) (p : ι → Prop)
    (ht : ∀ i ∈ S, m ≤ t i) :
    pay S t p = m * pay S (fun _ => 1) p +
      pay (S.filter fun i => m < t i) (fun i => t i - m) p := by
  let T := S.filter fun i => m < t i
  let w := fun i => t i - m
  rw [pay_unit]
  split
  · rename_i h
    obtain ⟨i,hi,hp⟩ := h
    rw [mul_one]
    have hle : m ≤ pay S t p := (ht i hi).trans (le_pay hi hp)
    apply le_antisymm
    · apply pay_le (add_nonneg hm pay_nn)
      intro j hj hp'
      rcases lt_or_ge m (t j) with hh | hh
      · exact sub_le_iff_le_add'.mp (le_pay (S := T) (w := w) (mem_filter.mpr ⟨hj,hh⟩) hp')
      exact hh.trans (le_add_of_nonneg_right pay_nn)
    apply le_sub_iff_add_le'.mp
    apply pay_le (sub_nonneg.mpr hle)
    intro j hj hp'
    exact sub_le_sub (le_pay (S := S) (w := t) (mem_filter.mp hj).1 hp') le_rfl
  · rename_i h
    rw [mul_zero,zero_add]
    apply le_antisymm
    · exact pay_le pay_nn fun i hi hp => False.elim (h ⟨i,hi,hp⟩)
    exact pay_le pay_nn fun i hi hp => False.elim (h ⟨i,(mem_filter.mp hi).1,hp⟩)

private theorem layer_right (t w : ι → ℚ) (m : ℚ) (hm : 0 ≤ m) (p : ι → Prop)
    (ht : ∀ i ∈ S, m ≤ t i) :
    pay S (fun i => t i * w i) p ≤ m * pay S w p +
      pay (S.filter fun i => m < t i) (fun i => (t i-m)*w i) p := by
  apply pay_le (add_nonneg (mul_nonneg hm pay_nn) pay_nn)
  intro i hi hp
  have he := mul_le_mul_of_nonneg_left (le_pay (S := S) (w := w) hi hp) hm
  rcases (ht i hi).eq_or_lt with rfl | hl
  · exact he.trans (le_add_of_nonneg_right pay_nn)
  have he' := le_pay (S := S.filter fun j => m < t j) (w := fun j => (t j-m)*w j)
    (mem_filter.mpr ⟨hi,hl⟩) hp
  rw [sub_mul] at he'
  linarith

theorem transfer (A : Total X) (B : Total Y) (p : X → ι → Prop) (q : Y → ι → Prop)
    (t w : ι → ℚ) (ht : ∀ i ∈ S, 0 ≤ t i)
    (h : ∀ T ⊆ S, B.eval (fun y => pay T w (q y)) ≤ A.eval (fun x => pay T (fun _ => 1) (p x))) :
    B.eval (fun y => pay S (fun i => t i*w i) (q y)) ≤ A.eval (fun x => pay S t (p x)) := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | h0
    · have he (w : ι → ℚ) (p : ι → Prop) : pay S w p = 0 :=
        le_antisymm (pay_le le_rfl (by simp [h0])) pay_nn
      simp only [he,A.zero,B.zero,le_refl]
    obtain ⟨i,hi,hmin⟩ := exists_min_image S t h0
    let T := S.filter fun j => t i < t j
    have hs : T ⊂ S := ⟨filter_subset _ _,fun h => (lt_irrefl _ (mem_filter.mp (h hi)).2)⟩
    have hv := ih T hs (fun j => t j - t i)
      (fun j hj => sub_nonneg.mpr (hmin j (hs.1 hj))) (fun U hu => h U (hu.trans hs.1))
    have hu := A.add (fun x => t i * pay S (fun _ => 1) (p x))
      (fun x => pay T (fun j => t j - t i) (p x))
    rw [A.scale] at hu
    have he (x : X) := layer_left t (t i) (ht i hi) (p x) hmin
    simp_rw [he]
    rw [hu]
    apply le_trans (B.mono fun y => layer_right t w (t i) (ht i hi) (q y) hmin)
    rw [B.add,B.scale]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (Subset.refl _)) (ht i hi)) hv

end HerzogSchonheim.Exponents
