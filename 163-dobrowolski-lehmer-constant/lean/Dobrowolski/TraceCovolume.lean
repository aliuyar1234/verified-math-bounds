import Dobrowolski.TraceLattice
import Dobrowolski.PackingVolume
import Dobrowolski.PackingGamma

namespace Dobrowolski.TraceLattice

open NumberField NumberField.mixedEmbedding Module MeasureTheory ZSpan Finset Metric
open scoped ENNReal NNReal Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def integerMap : 𝓞 K →+ euclidean.mixedSpace K where
  toFun x := embed K (x:K)
  map_zero' := by simp [embed]
  map_add' x y := by simp [embed]

theorem integerMap_injective : Function.Injective (integerMap K) := by
  intro x y he
  apply Subtype.ext
  exact mixedEmbedding_injective K (((scale K).injective ((euclidean.toMixed K).symm.injective he)))

theorem span_scaled : (Submodule.span ℤ (Set.range (scaledBasis K))).toAddSubgroup =
    (integerMap K).range := by
  let e := (scale K).trans (euclidean.toMixed K).symm.toLinearEquiv
  have he : Set.range (scaledBasis K) = e '' Set.range (latticeBasis K) := by
    rw [← Set.range_comp]
    rfl
  change (Submodule.span ℤ (Set.range (scaledBasis K))).toAddSubgroup = _
  rw [he]
  change (Submodule.span ℤ ((e.restrictScalars ℤ).toLinearMap '' _)).toAddSubgroup = _
  rw [← Submodule.map_span,span_latticeBasis]
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,rfl⟩ := hw
    exact ⟨a,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨mixedEmbedding K (v:K),⟨v,rfl⟩,rfl⟩

/-- Blichfeldt's colored packing estimate in the scaled embedding of the
actual ring of integers, with its discriminant as covolume. -/
theorem colored_trace_discriminant (r : Finset (K →ₐ[ℚ] ℂ))
    (hr : ∀ σ ∈ r, ∀ x : 𝓞 K, (σ (x:K)).im = 0) :
    let m : ℝ := Fintype.card (K →ₐ[ℚ] ℂ)
    let D := Real.sqrt (max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card)))
    ENNReal.ofReal (volume.real (ball (0:euclidean.mixedSpace K) 1) *
      (D/Real.sqrt 2)^(Module.finrank ℚ K)/(1+(Module.finrank ℚ K:ℝ)/2)) ≤
      41*(NNReal.sqrt ‖NumberField.discr K‖₊ : ℝ≥0∞) := by
  let G := (integerMap K).range
  let E := euclidean.mixedSpace K
  let f : 𝓞 K ≃+ G := AddEquiv.ofBijective (integerMap K).rangeRestrict
    ⟨fun _ _ h => integerMap_injective K (congrArg Subtype.val h),(integerMap K).rangeRestrict_surjective⟩
  let m : ℝ := Fintype.card (K →ₐ[ℚ] ℂ)
  let q := max m ((1725/1000:ℝ)*r.card-(340/1000:ℝ)*(m-r.card))
  have hm : 0 < m := by dsimp [m]; rw [AlgHom.card]; exact_mod_cast Module.finrank_pos
  have hq : 0 < q := hm.trans_le (le_max_left ..)
  have : Countable (𝓞 K) := (RingOfIntegers.basis K).equivFun.injective.countable
  have := Countable.of_equiv (𝓞 K) f.toEquiv
  obtain ⟨e,he,hs,hw⟩ := TraceLength.exceptional_set (𝓞 K)
  let s := e.map f.toEquiv.toEmbedding
  have hsym (g : G) (hg : g ∈ s) : -g ∈ s := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨-a,hs a ha,map_neg f a⟩
  have hsep (g : G) (hg : g ≠ 0) (hn : g ∉ s) : Real.sqrt q ≤ ‖(g:E)‖ := by
    obtain ⟨a,rfl⟩ := f.surjective g
    have hn' : a ∉ e := fun ha => hn (mem_map.mpr ⟨a,ha,rfl⟩)
    have ha : a ≠ 0 := fun h => hg (by simp [h])
    have hh := TraceLength.trace_length a ha (hw a hn') r (fun σ hσ => hr σ hσ a)
    apply (Real.sqrt_le_iff).mpr
    exact ⟨norm_nonneg _, (embed_length K (a:K)).symm ▸ hh⟩
  have hF : IsAddFundamentalDomain G (fundamentalDomain (scaledBasis K)) volume := by
    let S := (Submodule.span ℤ (Set.range (scaledBasis K))).toAddSubgroup
    have H (H' : AddSubgroup E) (heq : S = H') : IsAddFundamentalDomain H' (fundamentalDomain (scaledBasis K)) volume := by
      subst H'
      exact ZSpan.isAddFundamentalDomain (scaledBasis K) volume
    exact H G (span_scaled K)
  have hpack := blichfeldt_covolume G hF s hsym (Real.sqrt_pos.mpr hq) hsep
  rw [euclidean.finrank,scaled_covolume] at hpack
  apply hpack.trans
  apply mul_le_mul_left
  apply le_trans (ENNReal.ofReal_le_ofReal (show (s.card:ℝ)+1 ≤ 41 by
    dsimp [s]; rw [card_map]; exact_mod_cast (show e.card+1≤41 by omega)))
  norm_num

end Dobrowolski.TraceLattice
