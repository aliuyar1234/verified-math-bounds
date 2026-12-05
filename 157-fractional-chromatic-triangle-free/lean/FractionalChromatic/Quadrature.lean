import FractionalChromatic.QuadratureCore

namespace FractionalChromatic.Quadrature

private theorem check_4_8018 : passes 4 8018 2323 = true := by decide +kernel
private theorem check_5_31899 : passes 5 31899 8240 = true := by decide +kernel
private theorem check_4_34516 : passes 4 34516 10000 = true := by decide +kernel
private theorem check_5_38713 : passes 5 38713 10000 = true := by decide +kernel
private theorem check_6_42674 : passes 6 42674 10000 = true := by decide +kernel
private theorem check_7_46454 : passes 7 46454 10000 = true := by decide +kernel
private theorem check_8_50087 : passes 8 50087 10000 = true := by decide +kernel
private theorem check_9_53600 : passes 9 53600 10000 = true := by decide +kernel
private theorem check_10_57010 : passes 10 57010 10000 = true := by decide +kernel
private theorem check_11_60332 : passes 11 60332 10000 = true := by decide +kernel
private theorem check_12_63577 : passes 12 63577 10000 = true := by decide +kernel
private theorem check_13_66754 : passes 13 66754 10000 = true := by decide +kernel
private theorem check_14_69870 : passes 14 69870 10000 = true := by decide +kernel
private theorem check_15_72931 : passes 15 72931 10000 = true := by decide +kernel
private theorem check_16_75942 : passes 16 75942 10000 = true := by decide +kernel

theorem degree_four_grid : (2323 : Rat) / 8018 < RSum 4 mesh := by
  exact RSum_gt_of_passes (d := 4) (p := 8018) (q := 2323) check_4_8018 (by decide)

theorem degree_five_grid : (8240 : Rat) / 31899 < RSum 5 mesh := by
  exact RSum_gt_of_passes (d := 5) (p := 31899) (q := 8240) check_5_31899 (by decide)

private structure CheckedRow where
  d : Nat
  p : Nat
  q : Nat
  checked : passes d p q = true
  positive : 0 < p

private def rows : List CheckedRow := [
  ⟨4, 34516, 10000, check_4_34516, by decide⟩,
  ⟨5, 38713, 10000, check_5_38713, by decide⟩,
  ⟨6, 42674, 10000, check_6_42674, by decide⟩,
  ⟨7, 46454, 10000, check_7_46454, by decide⟩,
  ⟨8, 50087, 10000, check_8_50087, by decide⟩,
  ⟨9, 53600, 10000, check_9_53600, by decide⟩,
  ⟨10, 57010, 10000, check_10_57010, by decide⟩,
  ⟨11, 60332, 10000, check_11_60332, by decide⟩,
  ⟨12, 63577, 10000, check_12_63577, by decide⟩,
  ⟨13, 66754, 10000, check_13_66754, by decide⟩,
  ⟨14, 69870, 10000, check_14_69870, by decide⟩,
  ⟨15, 72931, 10000, check_15_72931, by decide⟩,
  ⟨16, 75942, 10000, check_16_75942, by decide⟩]

theorem degree_table_grid (d p q : Nat) (h : (d,p,q) ∈ table) :
    (q : Rat) / p < RSum d mesh := by
  have eqTable : rows.map (fun r => (r.d,r.p,r.q)) = table := rfl
  rw [← eqTable] at h
  obtain ⟨r, _, prop⟩ := List.mem_map.mp h
  have e := Prod.mk.inj prop
  obtain ⟨rfl, e'⟩ := e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  exact RSum_gt_of_passes (d := r.d) (p := r.p) (q := r.q) r.checked r.positive

end FractionalChromatic.Quadrature
