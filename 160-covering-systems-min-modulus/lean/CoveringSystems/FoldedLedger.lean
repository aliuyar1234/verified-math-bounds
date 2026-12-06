import CoveringSystems.FoldedCore

namespace CoveringSystems.FixedLaw
open DivisorModel PrimeStage

def foldBranch (p a w : Nat) (k : Nat) (child : Nat → α) : Ledger α :=
  match k with
  | 0 => [(child 0,w)]
  | k+1 => ((List.range (k+1)).map fun e => (child e,massWord p a w e))++
      [(child (k+1),tailWord p a w (k+1))]

private theorem join_integrals (xs ys : Ledger α) (f : α → Rat) :
    integrate (xs++ys) f=integrate xs f+integrate ys f := by
  simp only [integrate,List.map_append,List.sum_append]

theorem foldBranch_sound (b : PrimeStage) {a k w : Nat} (ha : a≤5000)
    (hs : b.δ=(a:Rat)/10000) (hk : k≤b.depth+1) (child : Nat → α) (f : α → Rat) (hf : ∀ x,0≤f x) :
    integrate (foldBranch b.prime a w k child) f ≤ (w:Rat)*
      mass (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => f (child (min e k))) := by
  cases k with
  | zero =>
    have h := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (f (child 0))
    simp only [Rat.one_mul,Exponent.law_total] at h
    simp [foldBranch,integrate,h,Rat.add_zero]
  | succ k =>
    rw [folded_mean b (by omega : k≤b.depth) (fun e => f (child e)),foldBranch,join_integrals]
    have T := Rat.mul_le_mul_of_nonneg_right (tailWord_le b ha hs w (k+1)) (hf (child (k+1)))
    have S : integrate (((List.range (k+1)).map fun e => (child e,massWord b.prime a w e))) f ≤
        (w:Rat)*((List.range (k+1)).map (fun e => Exponent.atom b.u (Fibre.cap b.δ) e*f (child e))).sum := by
      unfold integrate; rw [List.map_map,← sum_scale]; apply sum_bound
      intro e _
      have h := Rat.mul_le_mul_of_nonneg_right (massWord_le b ha hs w e) (hf (child e))
      change _*f (child e) ≤ _; grind only
    simp only [integrate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero] at T ⊢
    unfold integrate at S; grind only

/-- State-dependent truncation of each prime exponent keeps the full endpoint mass. -/
theorem folded_evolve (b : PrimeStage) {a : Nat} (ha : a≤5000) (hs : b.δ=(a:Rat)/10000)
    {bs : List PrimeStage} {xs : Ledger α} {R : α → List Nat → Prop} (prev : Represents bs xs R)
    (k : α → Nat) (small : ∀ x, k x≤b.depth+1) (next : α → Nat → β) (P : β → List Nat → Prop)
    (project : ∀ x ds, R x ds → ∀ e, P (next x (min e (k x))) (extend b.prime ds e)) :
    Represents (bs++[b]) (xs.flatMap fun (x,w) => foldBranch b.prime a w (k x) (next x)) P := by
  intro f g hf hg agree
  let law := Exponent.law b.u (Fibre.cap b.δ) b.depth
  let F (x : α) := mass law (fun e => f (next x (min e (k x))))
  let G (ds : List Nat) := expectation [b] g ds
  have non (v : Nat → Rat) (h : ∀ e,0≤v e) : 0≤mass law v := by
    have result := mass_mono (law_positive b) (f:=fun _ => 0) h
    have z := mass_mul_right law (fun _ => 1) 0
    simp only [Rat.mul_zero] at z
    rwa [z] at result
  have lower := prev F G (fun x => non _ (fun e => hf _))
    (fun ds => by rw [show G ds=mass law (fun e => g (extend b.prime ds e)) from expectation_step ..]; exact non _ (fun _ => hg _))
    (fun x ds rel => by
      change mass law _≤expectation [b] g ds
      rw [expectation_step]; exact mass_mono (law_positive b) (fun e => agree _ _ (project x ds rel e)))
  let branch (x : α × Nat) := foldBranch b.prime a x.2 (k x.1) (next x.1)
  have inside (ys : Ledger α) : integrate (ys.flatMap branch) f ≤ integrate ys F := by
    induction ys with
    | nil => exact Rat.le_refl
    | cons x ys ih =>
      rw [List.flatMap_cons,join_integrals]
      have one := foldBranch_sound (w:=x.2) b ha hs (small x.1) (next x.1) f hf
      change integrate (foldBranch b.prime a x.2 (k x.1) (next x.1)) f+_ ≤ (x.2:Rat)*F x.1+integrate ys F
      change _ ≤ (x.2:Rat)*F x.1 at one
      grind only
  rw [expectation_concat]
  exact Rat.le_trans (inside xs) lower

end CoveringSystems.FixedLaw
