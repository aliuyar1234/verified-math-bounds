import DiffBases.LeafBounds

open MeasureTheory Real

namespace DiffBases.Certificate

private theorem fixed_sub (a b : ℤ) : decode (a-b)=decode a-decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem fixed_strict {a b : ℤ} (h : a < b) : decode a < decode b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num [unit])

theorem domain_box_bounds {i : Inputs} {b : Box} {w : Witness} (hd : witnessDomain i b w=true) :
    0 < b.pl ∧ 0 ≤ b.xl ∧ b.xl < unit ∧ b.xh ≤ unit ∧ arcDomain i i.radius=true := by
  by_cases H : (0 < b.pl && 0 ≤ b.xl && b.xl < unit && b.xh ≤ unit && arcDomain i i.radius)=true
  · simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using H
  · simp [witnessDomain,H] at hd

/-- Only the single-radius and probe witnesses can contain an actual
candidate. The direct peak, mass and local-cap comparisons contradict
the directed enclosures of the actual seed. -/
theorem Candidate.analytic_witness {μ : Measure ℝ} {i : Inputs} {L : ℝ} (C : Candidate i μ L)
    (hr : 0 < decode i.radius) (hk : 0 ≤ i.extraCurve) :
    (∃ n, C.witness = .single n) ∨ ∃ f m, C.witness = .probe f m := by
  let S := C.seed
  let b := C.box
  let p := ∫ x, circleWindow L (decode i.radius) (C.center:AddCircle L) x ∂μ
  let a := div b.pl (unit-b.xl)
  let v := mulUp (mulUp i.radius i.radius) b.xh
  have H := C.accepted_eq
  have D := domain_box_bounds C.domain_eq
  have hpeak := peak_sound S i hr rfl C.upper hk C.extra C.local_cost
  have E := box_enclosures S hr C.contains D.2.2.1 hpeak C.seed_arc
  have hu : (0:ℝ) < unit := by norm_num [unit]
  have hplo : decode b.pl ≤ p := (div_le_iff₀ hu).mpr C.contains.pl
  have hphi : p ≤ decode b.ph := (le_div_iff₀ hu).mpr C.contains.ph
  have pureBool (v : Bool) : (pure v : Id Bool)=v := rfl
  cases hw : C.witness with
  | empty => simp [hw,accepted] at H
  | single n => exact Or.inl ⟨n,rfl⟩
  | probe f m => exact Or.inr ⟨f,m,rfl⟩
  | peak =>
    simp only [hw,accepted,Id.run,pureBool,decide_eq_true_eq] at H
    change min b.ph (peak i) < b.pl at H
    have H' := fixed_strict H
    rcases le_total b.ph (peak i) with h | h
    · rw [min_eq_left h] at H'; linarith
    · rw [min_eq_right h] at H'; linarith
  | mass =>
    simp only [hw,accepted,Id.run,pureBool,decide_eq_true_eq] at H
    exact (not_lt_of_ge (E.lower.trans E.upper) (fixed_strict H)).elim
  | localBound =>
    simp only [hw,accepted,Id.run,pureBool,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
      List.all_eq_true,decide_eq_true_eq] at H
    obtain ⟨q,hq,hk0,hcap⟩ := C.local_cost H.1
    have ht := H.2 q hq
    change _ < a at ht
    let u := mulUp q.curve v
    change (if u < unit then divUp q.upper (unit-u) else unit)<a at ht
    by_cases ok : u < unit
    · simp only [ok,↓reduceIte] at ht
      have hden := fixed_strict ok
      rw [dunit] at hden
      have hv := (mul_le_mul_of_nonneg_left E.variance ((decoded_nonneg_iff _).mpr hk0)).trans (mulUp_sound q.curve v)
      have hh : S.mass ≤ decode (divUp q.upper (unit-u)) := by
        apply le_trans _ (divUp_sound _ _ (by omega))
        rw [fixed_sub,dunit]
        apply (le_div_iff₀ (sub_pos.mpr hden)).mpr
        change decode q.curve*S.variance ≤ decode u at hv
        exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) S.mass_pos.le).trans hcap
      exact (not_lt_of_ge (E.lower.trans hh) (fixed_strict ht)).elim
    · simp only [ok,↓reduceIte] at ht
      have ht' := fixed_strict ht
      rw [dunit] at ht'
      exact (not_lt_of_ge (E.lower.trans S.mass_le_one) ht').elim

end DiffBases.Certificate
