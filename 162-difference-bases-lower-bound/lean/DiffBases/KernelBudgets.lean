import DiffBases.LineModeData
import DiffBases.SupportModeData
import DiffBases.KernelCatalog
import DiffBases.KernelSpectral
import DiffBases.InputSoundness

namespace DiffBases.Certificate

open DiffBases.KernelGrid DiffBases.KernelGrid.Data MeasureTheory Real Set

def lineU := lookup lineBudget
private def thetaRat : ℚ := 4493409457909/1000000000000
private def diamRoot : ℚ := 2444309155996740932717/250000000000000000000000
def supportU (j : ℕ) (w : ℚ) : ℚ :=
  if w = thetaRat then ((j:ℚ)+1)/50*diamRoot else lookup supportBudget w

private def scaled (z : ℤ) := (z:ℚ)/100000000000000
private def capValid (p : Polynomial) (c : Cap) (u : ℚ → ℚ) : Bool :=
  decide (0 < p.normalization ∧ p.atZero = 1 ∧ p.curvature ≤ scaled c.curve ∧ p.upper u ≤ scaled c.upper)
private def overlapValid (p : Polynomial) (c : Overlap) (u : ℚ → ℚ) : Bool :=
  decide (0 < p.normalization ∧ scaled c.atZero ≤ p.atZero ∧ p.curvature ≤ scaled c.curve ∧ p.upper u ≤ scaled c.upper)

private def lineCaps (i : Inputs) : Bool :=
  i.localCaps.length == 1 && i.localCaps.all (fun c ↦ capValid pruned c lineU) &&
  i.overlap.length == 9 && (overlapFamily.zip (i.overlap.drop 3)).all
    (fun (b,c) ↦ overlapValid b.1 c lineU)

private def diamCaps (j : ℕ) (i : Inputs) : Bool :=
  i.localCaps.length == 25 &&
    (supportFamily.zip i.localCaps).all (fun (b,c) ↦ capValid b.1 c (supportU j))

set_option maxHeartbeats 0 in
private theorem line_cap_enclosures : (lineBranches.all (fun b ↦ lineCaps b.1)) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem support_cap_enclosures :
    (diameterBranches.zipIdx.all (fun (b,j) ↦ diamCaps j b.1)) = true := by decide +kernel

private def presentLine (p : Polynomial) : Bool := p.modes.all (fun v ↦ present lineBudget v.frequency)
private def presentSupport (p : Polynomial) : Bool := p.modes.all (fun v ↦
  v.frequency == thetaRat || present supportBudget v.frequency)

set_option maxHeartbeats 0 in
theorem all_line_spectral_modes : presentLine pruned = true ∧
    overlapFamily.all (fun b ↦ presentLine b.1) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem all_support_spectral_modes : supportFamily.all (fun b ↦ presentSupport b.1) = true := by decide +kernel

structure CapEnclosure (p : Polynomial) (c : Cap) (u : ℚ → ℚ) : Prop where
  normalized : 0 < p.normalization
  atZero : p.atZero = 1
  curve : (p.curvature:ℝ) ≤ decode c.curve
  integral : (p.upper u:ℝ) ≤ decode c.upper

structure OverlapEnclosure (p : Polynomial) (c : Overlap) (u : ℚ → ℚ) : Prop where
  normalized : 0 < p.normalization
  atZero : decode c.atZero ≤ (p.atZero:ℝ)
  curve : (p.curvature:ℝ) ≤ decode c.curve
  integral : (p.upper u:ℝ) ≤ decode c.upper

private theorem scale_cast (z : ℤ) : (scaled z:ℝ) = decode z := by simp [scaled,decode,unit]

private theorem cap_enclosure {p : Polynomial} {c : Cap} {u : ℚ → ℚ} (h : capValid p c u = true) :
    CapEnclosure p c u := by
  simp only [capValid,decide_eq_true_eq] at h
  refine ⟨h.1,h.2.1,?_,?_⟩ <;> rw [← scale_cast]
  · exact_mod_cast h.2.2.1
  · exact_mod_cast h.2.2.2

private theorem overlap_enclosure {p : Polynomial} {c : Overlap} {u : ℚ → ℚ} (h : overlapValid p c u = true) :
    OverlapEnclosure p c u := by
  simp only [overlapValid,decide_eq_true_eq] at h
  refine ⟨h.1,?_,?_,?_⟩ <;> rw [← scale_cast]
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2.1
  · exact_mod_cast h.2.2.2

theorem line_pruned_enclosure (j : Fin 50) : (lineEntry j).1.localCaps.length = 1 ∧
    ∀ c ∈ (lineEntry j).1.localCaps, CapEnclosure pruned c lineU := by
  have H := List.all_eq_true.mp line_cap_enclosures _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  change lineCaps (lineEntry j).1 = true at H
  simp only [lineCaps,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H
  exact ⟨H.1.1.1,fun c hc ↦ cap_enclosure (H.1.1.2 c hc)⟩

theorem line_overlap_enclosures (j : Fin 50) : (lineEntry j).1.overlap.length = 9 ∧
    ∀ b ∈ overlapFamily.zip ((lineEntry j).1.overlap.drop 3), OverlapEnclosure b.1.1 b.2 lineU := by
  have H := List.all_eq_true.mp line_cap_enclosures _ (List.getElem_mem (l:=lineBranches) (n:=j.val) (line_metadata.1.symm ▸ j.isLt))
  change lineCaps (lineEntry j).1 = true at H
  simp only [lineCaps,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H
  exact ⟨H.1.2,fun b hb ↦ overlap_enclosure (H.2 b hb)⟩

theorem support_enclosures (j : Fin 50) : (diameterEntry j).1.localCaps.length = 25 ∧
    ∀ b ∈ supportFamily.zip (diameterEntry j).1.localCaps, CapEnclosure b.1.1 b.2 (supportU j) := by
  have H := List.all_eq_true.mp support_cap_enclosures _ (List.getElem_mem (l:=diameterBranches.zipIdx) (n:=j.val)
    (by simpa only [List.length_zipIdx,diameter_metadata.1] using j.isLt))
  simp only [List.getElem_zipIdx,Nat.zero_add,diamCaps,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H
  exact ⟨H.1,fun b hb ↦ cap_enclosure (H.2 b hb)⟩

private theorem modulus_of_sinc {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1) {m w u : ℝ} (hu : 0 ≤ u) (hw : 0 < w)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t)
    (hcap : 1-2*m+2*m*(sin w/w) ≤ u^2) : spectralModulus (densityLaw f) w ≤ u := by
  rw [density_spectralModulus hf hnn,amplitude,Real.sqrt_le_iff]
  have H := fourier_budget hint hi m hw
  have hd : 0 ≤ ∫ t, (1-cos (w*t))*excess f m t :=
    integral_nonneg_of_ae ((excess_nonneg hnn hfloor).mono fun t ht ↦ mul_nonneg (sub_nonneg.mpr (cos_le_one _)) ht)
  exact ⟨hu,by linarith⟩

theorem support_mode_bounds {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable f)
    (hnn : ∀ x, 0 ≤ f x) (hi : ∫ x, f x = 1)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 10000/24347 ≤ correlation f t) (j : Fin 50)
    (hz : amplitude f trialFrequency ≤ ((j.val+1:ℝ)/50)*sqrt (11949294500179/125000000000000000))
    (p : Entry) (hp : p ∈ supportFamily) (v : Mode) (hv : v ∈ p.1.modes) :
    spectralModulus (densityLaw f) v.frequency ≤ supportU j v.frequency := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp all_support_spectral_modes p hp) v hv
  by_cases he : v.frequency=thetaRat
  · simp only [supportU,he,↓reduceIte,density_spectralModulus hf hnn]
    have hroot : sqrt (11949294500179/125000000000000000) ≤ (diamRoot:ℝ) := Real.sqrt_le_iff.mpr (by norm_num [diamRoot])
    have heq : (thetaRat:ℝ) = trialFrequency := by norm_num [thetaRat,trialFrequency]
    rw [heq]
    push_cast
    exact hz.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
  · simp [he] at H
    simp only [supportU,he,↓reduceIte]
    obtain ⟨hw,hu,hc⟩ := lookup_sound _ _ _ (by norm_num) supportBudget_sound H
    exact modulus_of_sinc hf hint hnn hi (by exact_mod_cast hu.le) hw hfloor
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hc)

end DiffBases.Certificate
