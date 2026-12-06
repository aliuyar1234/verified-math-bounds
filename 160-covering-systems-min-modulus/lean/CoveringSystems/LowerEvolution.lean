import CoveringSystems.FixedLaw

namespace CoveringSystems.FixedLaw
open DivisorModel PrimeStage

abbrev Ledger (α : Type) := List (α × Nat)

def integrate (xs : Ledger α) (f : α → Rat) : Rat :=
  (xs.map (fun x => (x.2 : Rat)*f x.1)).sum

def branch (p a k : Nat) (next : α → Nat → β) (x : α × Nat) : Ledger β :=
  (List.range k).map fun e => (next x.1 e, x.2*probability p a e / scale)

def evolve (p a k : Nat) (next : α → Nat → β) (xs : Ledger α) : Ledger β :=
  xs.flatMap (branch p a k next)

/-- Every nonnegative payment compatible with the relation can be paid from
the represented part of the full-cap distribution. -/
def Represents (bs : List PrimeStage) (xs : Ledger α) (R : α → List Nat → Prop) : Prop :=
  ∀ (f : α → Rat) (g : List Nat → Rat), (∀ x, 0 ≤ f x) → (∀ ds, 0 ≤ g ds) →
    (∀ x ds, R x ds → f x ≤ g ds) → integrate xs f ≤ (scale : Rat)*expectation bs g [1]

theorem represents_one (x : α) (R : α → List Nat → Prop) (h : R x [1]) :
    Represents [] [(x,scale)] R := by
  intro f g _ _ agree
  simpa only [integrate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,expectation]
    using Rat.mul_le_mul_of_nonneg_left (agree _ _ h) (Rat.natCast_nonneg (a := scale))

private theorem sum_positive (l : List α) (f : α → Rat) (h : ∀ a ∈ l, 0≤f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Rat.add_nonneg (h a (by simp)) (ih (fun x hx => h _ (by simp [hx])))

private theorem atom_nonneg (b : PrimeStage) (e : Nat) : 0 ≤ Exponent.atom b.u (Fibre.cap b.δ) e := by
  unfold Exponent.atom
  split
  · have := b.cap_bound; grind only
  · have hu := b.u_le_one
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos b.delta_lt)) (by grind only))
      (Rat.pow_nonneg (Rat.le_of_lt b.u_pos))

private def truncated (b : PrimeStage) (k : Nat) (f : Nat → Rat) : Rat :=
  ((List.range k).map (fun e => Exponent.atom b.u (Fibre.cap b.δ) e*f e)).sum

private theorem truncated_le (b : PrimeStage) (f g : Nat → Rat) {k : Nat} (hk : k≤b.depth+1)
    (hf : ∀ e, e<k → f e≤g e) (hg : ∀ e, 0≤g e) :
    truncated b k f ≤ mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) g := by
  let cut := fun e => if e<k then g e else 0
  have H := Exponent.sparse_mass b.u (Fibre.cap b.δ) b.depth k hk cut
    (by intro e he; simp [cut,Nat.not_lt.mpr he])
  have hm := mass_mono (law_positive b) (f := cut) (g := g)
    (fun e => by unfold cut; split <;> first | exact Rat.le_refl | exact hg e)
  apply Rat.le_trans _ hm
  rw [H]; apply sum_bound; intro e he
  simp only [cut,ite_eq_left (List.mem_range.mp he)]
  exact Rat.mul_le_mul_of_nonneg_left (hf e (List.mem_range.mp he)) (atom_nonneg b e)

private theorem branch_bound (b : PrimeStage) {a : Nat} (ha : a≤5000)
    (hs : b.δ=(a : Rat)/10000) (k : Nat) (next : α → Nat → β) (x : α × Nat)
    (f : β → Rat) (hf : ∀ y, 0≤f y) :
    integrate (branch b.prime a k next x) f ≤ (x.2 : Rat)*truncated b k (fun e => f (next x.1 e)) := by
  unfold integrate branch truncated
  rw [List.map_map,← sum_scale]
  apply sum_bound
  intro e _
  have h := Rat.mul_le_mul_of_nonneg_left (probability_le b ha hs e) (Rat.natCast_nonneg (a := x.2))
  have floor : ((x.2*probability b.prime a e/scale : Nat) : Rat) ≤
      (x.2 : Rat)*Exponent.atom b.u (Fibre.cap b.δ) e := by
    apply floor_bound (by decide : 0<scale)
    rw [Rat.natCast_mul]; grind only
  have H := Rat.mul_le_mul_of_nonneg_right floor (hf (next x.1 e))
  change _*f (next x.1 e) ≤ _
  grind only

private theorem integrate_append (xs ys : Ledger α) (f : α → Rat) :
    integrate (xs++ys) f=integrate xs f+integrate ys f := by
  unfold integrate; rw [List.map_append]
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.map_cons,List.cons_append,List.sum_cons,ih,Rat.add_assoc]

theorem evolve_represents (b : PrimeStage) {a k : Nat}
    (ha : a≤5000) (hs : b.δ=(a : Rat)/10000) (hk : k≤b.depth+1)
    {bs : List PrimeStage} {xs : Ledger α} {R : α → List Nat → Prop} (prev : Represents bs xs R)
    (next : α → Nat → β) (R' : β → List Nat → Prop)
    (project : ∀ x ds, R x ds → ∀ e, e<k → R' (next x e) (extend b.prime ds e)) :
    Represents (bs++[b]) (evolve b.prime a k next xs) R' := by
  intro f g hf hg agree
  let F (x : α) := truncated b k (fun e => f (next x e))
  let G (ds : List Nat) := expectation [b] g ds
  have Gnon (ds) : 0≤G ds := by
    unfold G; rw [expectation_step]
    have hm := mass_mono (law_positive b) (f := fun _ => 0) (g := fun e => g (extend b.prime ds e)) (fun e => hg _)
    have hz := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) 0
    simp only [Rat.mul_zero] at hz
    rw [hz] at hm; exact hm
  have h := prev F G (fun x => sum_positive _ _ (fun e _ => Rat.mul_nonneg (atom_nonneg b e) (hf _))) Gnon
    (by intro x ds rel
        unfold F G; rw [expectation_step]
        exact truncated_le b _ _ hk (fun e he => agree _ _ (project x ds rel e he)) (fun e => hg _))
  have inside (ys : Ledger α) : integrate (evolve b.prime a k next ys) f ≤ integrate ys F := by
    induction ys with
    | nil => exact Rat.le_refl
    | cons x ys ih =>
      have one := branch_bound b ha hs k next x f hf
      change integrate (branch b.prime a k next x++evolve b.prime a k next ys) f ≤ (x.2 : Rat)*F x.1+integrate ys F
      rw [integrate_append]; dsimp only [F] at *; grind only
  rw [expectation_concat]
  exact Rat.le_trans (inside xs) h

/-- Folding a large divisor count into the endpoint preserves the lower order
used by the threshold and the census. -/
theorem height_evolve (b : PrimeStage) {a k cap : Nat} (ha : a≤5000)
    (hs : b.δ=(a : Rat)/10000) (hk : k≤b.depth+1) {bs : List PrimeStage} {xs : Ledger Nat}
    (prev : Represents bs xs (fun h ds => h≤ds.length)) :
    Represents (bs++[b]) (evolve b.prime a k (fun h e => min cap (h*(e+1))) xs)
      (fun h ds => h≤ds.length) := by
  apply evolve_represents b ha hs hk prev
  intro x ds hx e _
  rw [length_extend]
  exact Nat.le_trans (Nat.min_le_right ..) (Nat.mul_le_mul_right _ hx)

end CoveringSystems.FixedLaw
