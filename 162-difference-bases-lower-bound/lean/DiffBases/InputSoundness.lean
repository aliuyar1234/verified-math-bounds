import DiffBases.Certificate.Results
import DiffBases.Branches

open Real MeasureTheory Set

namespace DiffBases.Certificate

/-- Scalar consequences of the input record. Here the floor is fixed at the
threshold being excluded, even when the candidate density has a higher floor. -/
structure ScalarBounds (i : Inputs) (m r : ℝ) (factor : ℤ) : Prop where
  periodFactor : i.factor = factor
  radius_eq : decode i.radius = r
  angle_eq : decode i.angle = trialFrequency
  floor_le : m ≤ decode i.mass
  floor_lo : decode (i.mass-1) ≤ m
  residual_le : decode i.residual ≤ 1-2*m
  target_le : decode i.target ≤ 1-2*m+4*m*r/3
  seed_eq : i.seedLow = i.target-divUp i.deficit (dist i i.radius)
  curvature_eq : i.curvature = 3509148623108410
  extraCurve_eq : i.extraCurve = 4136821135643092

private theorem metadata_at {bs : List (Inputs × Tree)} {n d r k D : ℤ}
    (h : (bs.zipIdx.all fun ⟨c,j⟩ ↦ metadata n d r k D j c.1) = true)
    (j : ℕ) (hj : j < bs.length) : metadata n d r k D j bs[j].1 = true := by
  have H := List.all_eq_true.mp h _ (List.getElem_mem (l := bs.zipIdx) (n := j) (by simpa using hj))
  simpa using H

private theorem deficit_rounds_up {D : ℤ} {j : ℕ} (i : Inputs)
    (h : i.deficit = -((-(D*(2500-(j:ℤ)*(j:ℤ))*unit))/(125000000000000000*2500))) :
    (D:ℝ)/125000000000000000*(1-((j:ℝ)/50)^2) ≤ decode i.deficit := by
  let den : ℤ := 125000000000000000*2500
  let a := -(D*(2500-(j:ℤ)*(j:ℤ))*unit)
  have he := Int.ediv_mul_le a (show den ≠ 0 by decide)
  have hre : ((a/den:ℤ):ℝ)*den ≤ a := by exact_mod_cast he
  rw [decode,h]
  change _ ≤ ((-(a/den) : ℤ) : ℝ)/unit
  push_cast
  unfold a at hre
  push_cast at hre
  norm_num [a,den,unit] at hre ⊢
  linarith

private theorem line_scalars {j : ℕ} {i : Inputs}
    (h : metadata 9737931 4000000 1100000000000 2 795527230409 j i = true) :
    ScalarBounds i (4000000/9737931) (11/1000) 2 ∧
    (795527230409:ℝ)/125000000000000000*(1-((j:ℝ)/50)^2) ≤ decode i.deficit := by
  simp only [metadata,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hF,hR⟩,hA⟩,hm⟩,hb⟩,ht⟩,hd⟩,hs⟩,hk⟩,he⟩ := h
  refine ⟨⟨hF,?_,?_,?_,?_,?_,?_,by simpa only [hR] using hs,hk,he⟩,deficit_rounds_up i hd⟩ <;>
    norm_num [decode,unit,trialFrequency,hR,hA,hm,hb,ht]

private theorem diameter_scalars {j : ℕ} {i : Inputs}
    (h : metadata 24347 10000 3900000000000 1 11949294500179 j i = true) :
    ScalarBounds i (10000/24347) (39/1000) 1 ∧
    (11949294500179:ℝ)/125000000000000000*(1-((j:ℝ)/50)^2) ≤ decode i.deficit := by
  simp only [metadata,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hF,hR⟩,hA⟩,hm⟩,hb⟩,ht⟩,hd⟩,hs⟩,hk⟩,he⟩ := h
  refine ⟨⟨hF,?_,?_,?_,?_,?_,?_,by simpa only [hR] using hs,hk,he⟩,deficit_rounds_up i hd⟩ <;>
    norm_num [decode,unit,trialFrequency,hR,hA,hm,hb,ht]

def lineEntry (j : Fin 50) : Inputs × Tree := lineBranches[j.val]'(line_metadata.1.symm ▸ j.isLt)
def diameterEntry (j : Fin 50) : Inputs × Tree := diameterBranches[j.val]'(diameter_metadata.1.symm ▸ j.isLt)

theorem line_branch_inputs {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m : ℝ} (hm : 4000000/9737931 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ j : Fin 50, ScalarBounds (lineEntry j).1 (4000000/9737931) (11/1000) 2 ∧
      amplitude f trialFrequency ≤ (j+1:ℝ)/50 * sqrt (795527230409/125000000000000000) ∧
      (∫ t, (1-cos (trialFrequency*t))*excess f (4000000/9737931) t) ≤ decode (lineEntry j).1.deficit := by
  have htrial := hfloor.mono (fun _ h ↦ hm.trans h)
  obtain ⟨j,hz,hd⟩ := density_angle_branch hf hnn hi (D:=795527230409/125000000000000000)
    (by norm_num) htrial (by linarith [trial_sinc_upper])
  obtain ⟨hs,hδ⟩ := line_scalars (metadata_at line_metadata.2 j (line_metadata.1.symm ▸ j.isLt))
  exact ⟨j,hs,hz,hd.trans hδ⟩

theorem diameter_branch_inputs {f : ℝ → ℝ} (hf : Integrable f) (hnn : ∀ x, 0 ≤ f x)
    (hi : ∫ x, f x = 1) {m : ℝ} (hm : 10000/24347 ≤ m)
    (hfloor : ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), m ≤ correlation f t) :
    ∃ j : Fin 50, ScalarBounds (diameterEntry j).1 (10000/24347) (39/1000) 1 ∧
      amplitude f trialFrequency ≤ (j+1:ℝ)/50 * sqrt (11949294500179/125000000000000000) ∧
      (∫ t, (1-cos (trialFrequency*t))*excess f (10000/24347) t) ≤ decode (diameterEntry j).1.deficit := by
  have htrial := hfloor.mono (fun _ h ↦ hm.trans h)
  obtain ⟨j,hz,hd⟩ := density_angle_branch hf hnn hi (D:=11949294500179/125000000000000000)
    (by norm_num) htrial (by linarith [trial_sinc_upper])
  obtain ⟨hs,hδ⟩ := diameter_scalars (metadata_at diameter_metadata.2 j (diameter_metadata.1.symm ▸ j.isLt))
  exact ⟨j,hs,hz,hd.trans hδ⟩

end DiffBases.Certificate
