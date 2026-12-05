import DiffBases.KernelRanges
import DiffBases.KernelBudgets
import DiffBases.KernelQuadratic

open Real MeasureTheory Set

namespace DiffBases.Certificate

open DiffBases.KernelGrid DiffBases.KernelGrid.Data

/-- Reflect about the tested center when it is in the right half of the
physical support. Adjacent position bins meet at their endpoints. -/
theorem support_position {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1001/1000)) :
    ∃ (j : Fin 25) (e : ℝ), (e=1 ∨ e= -1) ∧ ∀ x ∈ Icc (0:ℝ) (1001/1000),
      -((j.val:ℝ)+1)*40-2 ≤ 2000*(e*(x-c)) ∧ 2000*(e*(x-c)) ≤ 2000-(j.val:ℝ)*40+2 := by
  let d := 1001/1000-c
  let y := min c d
  have hc0 := hc.1
  have hc1 := hc.2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have h0 : 0 ≤ y := le_min hc0 hd
  have hmax : y ≤ 1001/2000 := by
    have ha := min_le_left c d
    have hb := min_le_right c d
    dsimp [y,d] at *; linarith
  let i := min ⌊50*y⌋₊ 24
  have hi : i < 25 := by dsimp [i]; omega
  have hl : (i:ℝ) ≤ 50*y :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hr : 50*y ≤ (i:ℝ)+1+1/20 := by
    have hf := Nat.lt_floor_add_one (50*y)
    dsimp [i]; push_cast
    rw [min_def]
    split <;> linarith
  rcases le_total c d with h | h
  · have hy : y=c := min_eq_left h
    refine ⟨⟨i,hi⟩,1,Or.inl rfl,?_⟩
    intro x hx
    dsimp
    constructor <;> linarith [hx.1,hx.2]
  · have hy : y=d := min_eq_right h
    refine ⟨⟨i,hi⟩,-1,Or.inr rfl,?_⟩
    intro x hx
    dsimp [d] at hy ⊢
    constructor <;> linarith [hx.1,hx.2]

theorem density_supported {f : ℝ → ℝ} (hs : Function.support f ⊆ Icc (0:ℝ) (1001/1000)) :
    ∀ᵐ x ∂densityLaw f, x ∈ Icc (0:ℝ) (1001/1000) := by
  rw [ae_iff]
  change (densityLaw f) ((Icc (0:ℝ) (1001/1000))ᶜ) = 0
  rw [densityLaw,withDensity_apply _ measurableSet_Icc.compl]
  calc
    _ = ∫⁻ _ in (Icc (0:ℝ) (1001/1000))ᶜ, (0:ENNReal) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
      have hf : f x = 0 := by
        by_contra hn
        exact hx (hs hn)
      simp [hf]
    _ = 0 := by simp

/-- An arbitrary chosen portion of the physical law can be tested at its own
barycenter. Only one of the twenty-five kernels needs to apply there. -/
theorem support_local_cap {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) (hs : Function.support f ⊆ Icc (0:ℝ) (1001/1000))
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f t) (j : Fin 50)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1001/1000)) {S : Set ℝ}
    (h1 : IntegrableOn (fun x : ℝ ↦ x-c) S (densityLaw f))
    (h2 : IntegrableOn (fun x : ℝ ↦ (x-c)^2) S (densityLaw f))
    (hmean : ∫ x in S, x-c ∂densityLaw f = 0) :
    ∃ k ∈ (diameterEntry j).1.localCaps,
      (densityLaw f).real S - decode k.curve*(∫ x in S, (x-c)^2 ∂densityLaw f) ≤ decode k.upper := by
  obtain ⟨b,e,he,hbin⟩ := support_position hc
  let p := (supportAt b).1
  obtain ⟨hlen,hall⟩ := support_enclosures j
  let k := (diameterEntry j).1.localCaps[b.val]'(hlen.symm ▸ b.isLt)
  have helem : (supportAt b,k) ∈ supportFamily.zip (diameterEntry j).1.localCaps := by
    have hlen' : supportFamily.length = 25 := by decide
    have hidx : b.val < (supportFamily.zip (diameterEntry j).1.localCaps).length := by simp [hlen',hlen]
    have H := List.getElem_mem (l:=supportFamily.zip (diameterEntry j).1.localCaps) (n:=b.val) hidx
    simpa only [List.getElem_zip,supportAt,k] using H
  have enc := hall _ helem
  change CapEnclosure p k (supportU j) at enc
  have hp : supportAt b ∈ supportFamily := List.getElem_mem ..
  have hvalid : ∀ v ∈ p.modes, v.term.valid = true := by
    intro v hv
    exact support_terms_valid b v hv
  let μ := densityLaw f
  let : IsProbabilityMeasure μ := density_probability hint hnn hi
  have hn : ∀ᵐ x ∂μ, 0 ≤ p.value (e*(x-c)) :=
    (density_supported hs).mono fun x hx ↦ support_nonnegative b (hbin x hx).1 (hbin x hx).2
  have L := p.local_quadratic μ he enc.normalized hvalid hn h1 h2 hmean
  have U := p.spectral_bound enc.normalized hvalid μ (supportU j)
    (support_mode_bounds hf hint hnn hi hfloor j hz _ hp) c e he
  rw [enc.atZero,Rat.cast_one,mul_one] at L
  have hs2 : 0 ≤ ∫ x in S, (x-c)^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  have C := mul_le_mul_of_nonneg_right enc.curve hs2
  exact ⟨k,List.getElem_mem ..,by linarith [U.trans enc.integral]⟩

end DiffBases.Certificate
