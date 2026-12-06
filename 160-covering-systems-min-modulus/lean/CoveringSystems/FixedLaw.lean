import CoveringSystems.StrikeGrid

namespace CoveringSystems.FixedLaw
open DivisorModel PrimeStage
abbrev scale := StrikeGrid.scale

/-- The factor on an exact exponent before the final folded atom. -/
def probability (p a e : Nat) : Nat :=
  if e=0 then (scale*(p*(10000-a)-10000))/(p*(10000-a))
  else scale*10000*(p-1)/(p^(e+1)*(10000-a))

theorem floor_bound {n d : Nat} {x : Rat} (hd : 0<d) (h : (n : Rat) ≤ x*(d : Rat)) :
    ((n/d : Nat) : Rat) ≤ x := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hd)
  have he := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self n d)
  rw [Rat.natCast_mul] at he; exact Rat.le_trans he h

theorem probability_le (b : PrimeStage) {a : Nat} (ha : a ≤ 5000) (hs : b.δ=(a : Rat)/10000)
    (e : Nat) : (probability b.prime a e : Rat) ≤
      (scale : Rat)*Exponent.atom b.u (Fibre.cap b.δ) e := by
  let p := b.prime
  let d := 10000-a
  have hp := b.oneLt
  have hd : 0<d := by dsimp [d]; omega
  have H := congrArg (fun n : Nat => (n : Rat)) (show d+a=10000 by dsimp [d]; omega)
  simp only [Rat.natCast_add] at H
  have hc : (d : Rat)*Fibre.cap b.δ=10000 := by have := Fibre.cap_cancel b.delta_lt; rw [hs] at this ⊢; grind only
  have hu : (p : Rat)*b.u=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (by dsimp [p]; omega)))
  have ht := congrArg (fun n : Nat => (n : Rat)) (show p-1+1=p by dsimp [p]; omega)
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at ht
  by_cases he : e=0
  · subst e
    unfold probability Exponent.atom
    simp only [ite_true]
    apply floor_bound (Nat.mul_pos (by omega) hd)
    change (↑(scale*(p*d-10000)) : Rat) ≤ ↑scale*(1-Fibre.cap b.δ*b.u)*↑(p*d)
    have hq : 10000 ≤ p*d := by
      have hh := Nat.mul_le_mul (show 2 ≤ p from hp) (show 5000 ≤ d by dsimp [d]; omega)
      omega
    have hh := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hq)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hh
    simp only [Rat.natCast_mul]
    have hcoeff : (Fibre.cap b.δ*b.u)*((p : Rat)*(d : Rat))=10000 := by
      calc
        _ = ((d : Rat)*Fibre.cap b.δ)*((p : Rat)*b.u) := by grind only
        _ = _ := by rw [hu,hc,Rat.mul_one]
    have id : (1-Fibre.cap b.δ*b.u)*((p : Rat)*(d : Rat))=((p*d-10000 : Nat) : Rat) := by grind only
    rw [Rat.mul_assoc,id]; exact Rat.le_refl
  · simp only [probability,Exponent.atom,ite_eq_right he]
    apply floor_bound (Nat.mul_pos (Nat.pow_pos (by omega)) hd)
    have powid := PrimeStep.power_inv_cancel (p := p) (by dsimp [p]; omega) e
    change ((p^e : Nat) : Rat)*b.u^e=1 at powid
    have heq : (1-b.u)*(p : Rat)=((p-1 : Nat) : Rat) := by grind only
    change (↑(scale*10000*(p-1)) : Rat) ≤ ↑scale*(Fibre.cap b.δ*(1-b.u)*b.u^e)*↑(p^(e+1)*d)
    rw [Nat.pow_succ]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    calc
      _ = (scale : Rat)*((d : Rat)*Fibre.cap b.δ)*((1-b.u)*(p : Rat))*(((p^e : Nat) : Rat)*b.u^e) := by rw [hc,heq,powid,Rat.mul_one]
      _ ≤ _ := by grind only

theorem sum_bound {l : List α} {f g : α → Rat} (h : ∀ e ∈ l, f e ≤ g e) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih => have h1 := h x (by simp); have h2 := ih (fun e he => h e (by simp [he])); simp only [List.map_cons,List.sum_cons]; grind only

private theorem sum_natCast (l : List α) (f : α → Nat) :
    (((l.map f).sum : Nat) : Rat) = (l.map (fun x => (f x : Rat))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem sum_scale (l : List α) (f : α → Rat) (s : Rat) :
    (l.map (fun e => s*f e)).sum=s*(l.map f).sum := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons e l ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

/-- Retaining any initial segment of the exponent law and rounding a weighted
continuation down gives a lower expected value in the finite-depth model. -/
def lower (p a k : Nat) (f : Nat → Nat) :=
  ((List.range k).map (fun e => probability p a e*f e)).sum / scale

theorem lower_sound (b : PrimeStage) {a k : Nat}
    (ha : a ≤ 5000) (hs : b.δ=(a : Rat)/10000) (hk : k ≤ b.depth+1)
    (f : Nat → Nat) (g : Nat → Rat) (positive : ∀ e, 0 ≤ g e)
    (points : ∀ e, e<k → (f e : Rat) ≤ g e) :
    (lower b.prime a k f : Rat) ≤ mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) g := by
  let short := fun e => if e<k then g e else 0
  have hsparse := Exponent.sparse_mass b.u (Fibre.cap b.δ) b.depth k hk short
    (by intro e he; simp [short,Nat.not_lt.mpr he])
  have hm := mass_mono (law_positive b) (f := short) (g := g)
    (fun e => by unfold short; split <;> first | exact Rat.le_refl | exact positive e)
  apply floor_bound (by decide : 0 < scale)
  rw [sum_natCast]
  have hcell (e : Nat) (he : e ∈ List.range k) :
      ((probability b.prime a e*f e : Nat) : Rat) ≤
      (scale : Rat)*(Exponent.atom b.u (Fibre.cap b.δ) e*short e) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (probability_le b ha hs e) (Rat.natCast_nonneg (a := f e))
    have hnon := Rat.le_trans (Rat.natCast_nonneg (a := probability b.prime a e)) (probability_le b ha hs e)
    have h2 := Rat.mul_le_mul_of_nonneg_left (points e (List.mem_range.mp he)) hnon
    rw [Rat.natCast_mul]; simp only [short,ite_eq_left (List.mem_range.mp he)]
    grind only
  have h := sum_bound hcell
  rw [sum_scale,← hsparse] at h
  have hl := Rat.mul_le_mul_of_nonneg_left hm (Rat.natCast_nonneg (a := scale))
  grind only

end CoveringSystems.FixedLaw
