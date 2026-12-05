import CrossingVariants.FairCut

namespace CrossingVariants

private def extendColors (xs : List α) :=
  xs.map (fun v => (false,v)) ++ xs.map (fun v => (true,v))

def colorings : (n : Nat) → List (Mask n)
  | 0 => [()]
  | n+1 => extendColors (colorings n)

theorem coloring_count (n : Nat) : (colorings n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (extendColors (colorings n)).length = _
    simp [extendColors,ih,Nat.pow_succ]; omega

theorem colorings_complete (n : Nat) (c : Mask n) : c ∈ colorings n := by
  induction n with
  | zero => cases c; exact .head _
  | succ n ih =>
    obtain ⟨b,c⟩ := c
    change (b,c) ∈ extendColors (colorings n)
    cases b <;> simp [extendColors,ih]

theorem colorings_distinct (n : Nat) : (colorings n).Nodup := by
  induction n with
  | zero => change ([()] : List Unit).Nodup; decide
  | succ n ih =>
    change (extendColors (colorings n)).Nodup
    rw [extendColors,List.nodup_append]
    refine ⟨ih.map (fun v => (false,v)) (fun _ _ h e => h (Prod.mk.inj e).2),
      ih.map (fun v => (true,v)) (fun _ _ h e => h (Prod.mk.inj e).2),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy; simp

theorem fair_sum (n : Nat) (f : Mask n → Q) :
    expect (1/2) n f = total (colorings n) f/(2 : Q)^n := by
  have split {α : Type} (xs : List α) (g : Bool × α → Q) : total (extendColors xs) g =
      total xs (fun v => g (false,v))+total xs (fun v => g (true,v)) := by
    simp [extendColors,total,List.map_map,Function.comp_def,List.sum_append]
  have H (k) (g : Mask k → Q) : expect (1/2) k g*(2 : Q)^k = total (colorings k) g := by
    induction k with
    | zero => change g ()*2^0 = g ()+0; grind
    | succ k ih =>
      change mix (1/2) _ _ * (2 : Q)^(k+1) = total (extendColors (colorings k)) g
      apply Eq.trans _ (split (colorings k) (fun u : Bool × Mask k => g u)).symm
      rw [← ih,← ih,Rat.pow_succ]; unfold mix; grind
  have div := Rat.div_mul_cancel (a := total (colorings n) f) (Rat.ne_of_gt (Rat.pow_pos (n := n) (show (0 : Q)<2 by decide +kernel)))
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := (2 : Q)^n) _ (Rat.pow_pos (by decide +kernel)) <;>
    rw [H,div] <;> exact Rat.le_refl
end CrossingVariants
