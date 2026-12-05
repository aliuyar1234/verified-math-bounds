import DiffBases.ArcSoundness

namespace DiffBases.Certificate

def CandidateKernels (i : Inputs) (s : ℤ) : List Cap :=
  [⟨i.upper,i.curvature⟩,⟨i.extra,i.extraCurve⟩] ++
    (if i.factor == 2 && s ≤ 15*unit/100 then i.localCaps else [])

private theorem lower (a : ℤ) (ha : 0 ≤ a) : 0 ≤ decode a := by
  unfold decode unit; positivity

private theorem fixed_sub (a b : ℤ) : decode (a-b) = decode a-decode b := by
  unfold decode; push_cast; ring

private theorem height (z : ℤ) : decode (unit-z) = 1-decode z := by
  rw [fixed_sub]; norm_num [decode,unit]

/-- Every improving denominator spends the budget once on the seed and once
on the surrounding annulus. Its lower seed mass is safe precisely when the
coefficient subtracted in the replay is nonnegative. -/
theorem concentric_sound (i : Inputs) (a v s : ℤ) {A V total : ℝ} (ha : 0 ≤ a)
    (hA : decode a ≤ A) (hv : V ≤ decode v) (hann : A ≤ total)
    (hbase : total ≤ decode (arc i s))
    (hbudget : ∀ k ∈ CandidateKernels i s, 0 ≤ k.curve ∧
      A*(1-decode k.curve*V)+(total-A)*(1-decode k.curve*(decode s)^2) ≤ decode k.upper) :
    total ≤ decode (concentric i a v s) := by
  let step (acc : ℤ) (k : Cap) :=
    let h := unit-mulUp k.curve (mulUp s s)
    let seed := unit-mulUp k.curve v
    if 0 < h && h ≤ seed then min acc (divUp (k.upper-mul a (seed-h)) h) else acc
  change total ≤ decode ((CandidateKernels i s).foldl step (arc i s))
  have recurse (ks : List Cap) (acc : ℤ) (hacc : total ≤ decode acc)
      (hm : ∀ k ∈ ks, k ∈ CandidateKernels i s) : total ≤ decode (ks.foldl step acc) := by
    induction ks generalizing acc with
    | nil => exact hacc
    | cons k ks ih =>
      apply ih _ _ (fun z hz ↦ hm z (List.mem_cons_of_mem _ hz))
      obtain ⟨hk,H⟩ := hbudget k (hm k List.mem_cons_self)
      let h := unit-mulUp k.curve (mulUp s s)
      let seed := unit-mulUp k.curve v
      change total ≤ decode (if 0 < h && h ≤ seed then min acc (divUp (k.upper-mul a (seed-h)) h) else acc)
      by_cases good : 0 < h ∧ h ≤ seed
      · simp only [good.1,good.2,decide_true,Bool.and_self,↓reduceIte]
        have hpos : 0 < decode h := by
          unfold decode unit; exact div_pos (by exact_mod_cast good.1) (by norm_num)
        have hdiff : 0 ≤ decode (seed-h) := lower _ (sub_nonneg.mpr good.2)
        have hseed : decode seed ≤ 1-decode k.curve*V := by
          rw [show decode seed = _ from height _]
          exact sub_le_sub_left ((mul_le_mul_of_nonneg_left hv (lower _ hk)).trans (mulUp_sound _ _)) _
        have hh : decode h ≤ 1-decode k.curve*(decode s)^2 := by
          rw [show decode h = _ from height _]
          apply sub_le_sub_left
          exact (mul_le_mul_of_nonneg_left (by simpa [sq] using mulUp_sound s s) (lower _ hk)).trans (mulUp_sound _ _)
        have hmul := (mul_sound a (seed-h)).trans (mul_le_mul_of_nonneg_right hA hdiff)
        rw [fixed_sub] at hmul
        have hden : total ≤ decode (k.upper-mul a (seed-h))/decode h := by
          apply (le_div_iff₀ hpos).mpr
          rw [fixed_sub k.upper (mul a (seed-h))]
          have hmass := (lower a ha).trans hA
          linarith [mul_le_mul_of_nonneg_left hseed hmass,
            mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hann)]
        have hmin := hden.trans (divUp_sound _ _ good.1)
        rcases le_total acc (divUp (k.upper-mul a (seed-h)) h) with h | h
        · simpa only [min_eq_left h] using hacc
        · simpa only [min_eq_right h] using hmin
      · simpa only [Bool.and_eq_true,decide_eq_true_eq,good,↓reduceIte] using hacc
  exact recurse _ _ hbase (fun _ hk ↦ hk)

end DiffBases.Certificate
