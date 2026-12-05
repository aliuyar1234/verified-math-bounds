import AmbidextrousSofa.PhysicalCells

namespace AmbidextrousSofa.Slices
open Set MeasureTheory intervalIntegral

theorem finitePoseBody {S s m e z} (b : FinitePoses S s m e z) : SliceBody s z :=
  ⟨b.compact,b.horizontal,b.vertical⟩

theorem SliceBody.flip {s z} (b : SliceBody s z) : SliceBody (flipY z '' s) z := by
  refine ⟨b.compact.image (by unfold flipY;fun_prop),?_,?_⟩
  · rw [Set.image_image]
    exact b.proj
  · rintro _ ⟨p,hp,rfl⟩
    change 0 ≤ z-p.2 ∧ z-p.2 ≤ z
    constructor <;> linarith [(b.box p hp).1,(b.box p hp).2]

theorem SliceBody.flip_extrema {s z} (b : SliceBody s z) {x : ℝ} (hx : x ∈ Icc 0 1) :
    bottom (flipY z '' s) x=top s z x ∧ top (flipY z '' s) z x=bottom s x := by
  let t := flipY z '' s
  obtain ⟨hl,hu⟩ := extrema_mem b.compact (b.proj.symm ▸ hx)
  obtain ⟨hl',hu'⟩ := extrema_mem b.flip.compact (b.flip.proj.symm ▸ hx)
  have pl : (x,z-lower s x) ∈ t := mem_image_of_mem (flipY z) hl
  have pu : (x,z-upper s x) ∈ t := mem_image_of_mem (flipY z) hu
  have inv (y : ℝ) (hy : (x,y) ∈ t) : (x,z-y) ∈ s := by
    obtain ⟨⟨a,b⟩,hp,he⟩ := hy
    obtain ⟨ha,hb⟩ := Prod.ext_iff.mp he
    change a=x at ha
    change z-b=y at hb
    subst a y
    simpa using hp
  have hh₁ := ((fiber_interval b.flip.compact x) pu).1
  have hh₂ := ((fiber_interval b.flip.compact x) pl).2
  have hh₃ := ((fiber_interval b.compact x) (inv _ hl')).2
  have hh₄ := ((fiber_interval b.compact x) (inv _ hu')).1
  change lower t x=z-upper s x ∧ z-upper t x=lower s x
  change lower t x ≤ z-upper s x at hh₁
  change z-lower s x ≤ upper t x at hh₂
  change z-lower t x ≤ upper s x at hh₃
  change lower s x ≤ z-upper t x at hh₄
  constructor <;> linarith

noncomputable def gridLeft (n i : ℕ) : ℝ := (i:ℝ)/n
noncomputable def gridRight (n i : ℕ) : ℝ := ((i:ℝ)+1)/n

theorem grid_bounds {n i : ℕ} (hi : i<n) :
    0 ≤ gridLeft n i ∧ gridLeft n i < gridRight n i ∧ gridRight n i ≤ 1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt hi
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_lt_div_iff_of_pos_right hn).mpr (by linarith),?_⟩
  exact (div_le_one hn).mpr (by exact_mod_cast hi)

theorem mean_eq_cell {n : ℕ} (hn : 0<n) (i : ℕ) (f : ℝ → ℝ) :
    mean (gridLeft n i) (gridRight n i) f=cellAverage f n i := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  unfold mean gridLeft gridRight cellAverage
  have he : ((i:ℝ)+1)/n-(i:ℝ)/n=1/n := by ring
  rw [he,div_div_eq_mul_div]
  ring

theorem SliceBody.area_rows {s z} (b : SliceBody s z) {n : ℕ} (hn : 0<n) {T : ℝ} (hT : 0 ≤ T)
    (large : T*z^2 ≤ (volume s).toReal) (v : ℝ) :
    (2*T*v-1)*z+(∑ i ∈ Finset.range n, (cellAverage (bottom s) n i+cellAverage (top s z) n i))/(n:ℝ)
      ≤ T*v^2 := by
  have hh := averaged_deficit_row b.compact b.proj b.box hT large hn v
  apply le_trans _ hh
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hl,h,hr⟩ := grid_bounds (Finset.mem_range.mp hi)
  obtain ⟨hb,ht⟩ := b.integrable_extrema
  rw [← mean_eq_cell hn i,← mean_eq_cell hn i,← mean_eq_cell hn i,← mean_add
    (inside_integrable hb h.le hl hr) (inside_integrable ht h.le hl hr)]
  exact le_rfl

theorem FinitePoses.scaled_lower {S s : Set Plane} {m e : Fin 8} {z T : ℝ}
    (b : AmbidextrousSofa.FinitePoses S s m e z) (compact : IsCompact S)
    (hT : 0 ≤ T) (large : ENNReal.ofReal T ≤ volume S) : T*z^2 ≤ (volume s).toReal := by
  have he := ENNReal.toReal_mono compact.measure_lt_top.ne large
  rw [ENNReal.toReal_ofReal hT] at he
  rw [b.area,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg z)

end AmbidextrousSofa.Slices
