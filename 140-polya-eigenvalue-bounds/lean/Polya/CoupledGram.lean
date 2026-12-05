import Polya.GlobalSupport

noncomputable section
namespace Polya.GramReplay

private theorem evaluate_append (a b x y : List ℝ) (size : a.length=x.length) :
    evaluate (a++b) (x++y) = evaluate a x + evaluate b y := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [evaluate]
  | cons h t ih =>
    cases x with
    | nil => simp at size
    | cons v xs =>
      simp only [List.cons_append,evaluate]
      rw [ih xs (by simpa using size)]; ring

private theorem evaluate_weight (a x : List ℝ) (w : ℝ) :
    evaluate a (x.map (w*·)) = w*evaluate a x := by
  induction a generalizing x with
  | nil => simp [evaluate]
  | cons h tl ih =>
    cases x with
    | nil => simp [evaluate]
    | cons v xs => simp only [List.map_cons,evaluate,ih]; ring

/-- Two moment vectors can represent different Bernstein bins. Positivity
of their weighted matrix sum implies positivity for every exact list of
Gram factors, even when either summand is indefinite on its own. -/
theorem coupled_gram_nonnegative (A B : MatrixForms) (x y : List ℝ) (s t : ℝ)
    (width : A.length=x.length)
    (pos : ∀ u, 0≤s*evaluate (A.map (quadraticEntry · u)) x+
        t*evaluate (B.map (quadraticEntry · u)) y) (f : Factors) :
    0≤s*rawValue (contract A f) x+t*rawValue (contract B f) y := by
  let v := (x.map (s*·))++(y.map (t*·))
  have p : IsPositive (A++B) v := by
    intro u
    simp only [List.map_append,v]
    rw [evaluate_append _ _ _ _ (by simpa using width),evaluate_weight,evaluate_weight]
    exact pos u
  have h := contracted_gram_nonnegative p f
  simp only [contract,List.map_append,v] at h
  rw [evaluate_append _ _ _ _ (by simpa using width),evaluate_weight,evaluate_weight] at h
  exact h

end Polya.GramReplay

