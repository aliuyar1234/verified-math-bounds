import Grothendieck.BinEnclosures

namespace Grothendieck.Harmonic

/-- Only one angular Fourier mode can pair with a specified Wick monomial. -/
def matchingMode (a b : ℕ) : Option (Fin 97) :=
  let t : ℤ := (b : ℤ)-a+48
  if h : 0 ≤ t ∧ t.toNat < 97 then some ⟨t.toNat,h.2⟩ else none

private theorem matchingMode_iff (a b : ℕ) (k : Fin 97) :
    matchingMode a b = some k ↔ mode k+a-b=0 := by
  unfold matchingMode mode
  dsimp only
  split
  · rename_i h
    simp only [Option.some.injEq,Fin.ext_iff]
    omega
  · simp only [reduceCtorEq,false_iff]
    have := k.isLt
    omega

def sparseProjection (s : Array ℤ) (a b c d : ℕ) (r : Fin 96 → ℕ → ℕ → Enclosure) : Enclosure :=
  if a+c+1=b+d then
    match matchingMode a b with
    | none => Enclosure.exactValue 0
    | some k => Enclosure.sum Finset.univ fun i : Fin 96 => Enclosure.sum Finset.univ fun j : Fin 96 =>
        (Enclosure.exactValue (coefficient s i j k)).times ((r i a b).times (r j c d))
  else Enclosure.exactValue 0

theorem sparseProjection_contains (s : Array ℤ) (a b c d : ℕ)
    (r : Fin 96 → ℕ → ℕ → Enclosure)
    (hr : ∀ i u v, (r i u v).Contains (wickCell (edge i.castSucc) (edge i.succ) u v)) :
    (sparseProjection s a b c d r).Contains (binProjection s a b c d) := by
  unfold sparseProjection binProjection
  have vanish (i j : Fin 96) (k : Fin 97) (h : mode k+a-b ≠ 0 ∨ 1-mode k+c-d ≠ 0) :
      (coefficient s i j k : ℝ)*(binMoment i (mode k) a b *binMoment j (1-mode k) c d)=0 := by
    rcases h with h|h <;> simp [binMoment,h]
  split
  · rename_i htotal
    cases hm : matchingMode a b with
    | none =>
      have hz (i j : Fin 96) (k : Fin 97) := vanish i j k (Or.inl (fun h => by
        have := (matchingMode_iff a b k).2 h; rw [hm] at this; contradiction))
      simpa only [hz,Finset.sum_const_zero,Rat.cast_zero] using Enclosure.exact_contains 0
    | some k =>
      have h := (matchingMode_iff a b k).1 hm
      have h' : 1-mode k+c-d=0 := by omega
      apply Enclosure.sum_contains
      intro i _
      apply Enclosure.sum_contains
      intro j _
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simp only [binMoment,h,h',ite_true]
        exact Enclosure.times_contains (Enclosure.exact_contains _) (Enclosure.times_contains (hr _ _ _) (hr _ _ _))
      · intro l _ hl
        apply vanish _ _ _ (Or.inl ?_)
        intro hh
        have he := (matchingMode_iff a b l).2 hh
        rw [hm] at he
        exact hl (Option.some.inj he).symm
  · rename_i htotal
    have hz (i j : Fin 96) (k : Fin 97) := vanish i j k (by omega)
    simpa only [hz,Finset.sum_const_zero,Rat.cast_zero] using Enclosure.exact_contains 0

end Grothendieck.Harmonic
