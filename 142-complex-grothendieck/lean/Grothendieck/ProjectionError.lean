import Grothendieck.NormalizedSpectrum
import Grothendieck.Lookup

namespace Grothendieck.Harmonic

private theorem grid_pos : (0:ℝ)<Radial.shortGrid := by norm_num [Radial.shortGrid]

private theorem digit_size (word j : ℕ) :
    |(Radial.columnDigit word j:ℝ)/Radial.shortGrid|≤8 := by
  let t := (word >>> (Radial.digitBits*j)) % 2^Radial.digitBits
  have hh : t<2^116 := Nat.mod_lt _ (by decide)
  have he : |Radial.columnDigit word j|≤8*Radial.shortGrid := by
    change |(t:ℤ)-(2^115:ℤ)|≤8*(2^112:ℤ)
    rw [abs_le]
    norm_num at hh ⊢
    omega
  rw [abs_div,abs_of_pos grid_pos,div_le_iff₀ grid_pos]
  exact_mod_cast he

private theorem quantization {t : ℤ} {x : ℝ} (h : (GridBox.mk (t-1) (t+2)).Contains Radial.shortGrid x) :
    |x-(t:ℝ)/Radial.shortGrid|≤2/(Radial.shortGrid:ℝ) := by
  have hp := grid_pos
  obtain ⟨hl,hu⟩ := h
  dsimp only at hl hu
  push_cast at hl hu
  rw [abs_le]
  constructor <;> field_simp [hp.ne'] <;> linarith

/-- Uniform error of an unweighted squared projection. A digit holds a center on
the 2⁻¹¹² grid. The angular coefficient bound and 96 bins per axis suffice. -/
theorem projection_square_error (s : Array ℤ) (k : Fin 97) (u m v h : ℕ)
    (left right : Fin 96 → ℕ)
    (hx : ∀ i, (GridBox.mk (Radial.columnDigit (left i) u-1) (Radial.columnDigit (left i) u+2)).Contains
      Radial.shortGrid (normCell i u m))
    (hy : ∀ j, (GridBox.mk (Radial.columnDigit (right j) v-1) (Radial.columnDigit (right j) v+2)).Contains
      Radial.shortGrid (normCell j v h)) :
    let a (i : Fin 96) := (Radial.columnDigit (left i) u:ℝ)/Radial.shortGrid
    let b (j : Fin 96) := (Radial.columnDigit (right j) v:ℝ)/Radial.shortGrid
    let c := ∑ i : Fin 96, ∑ j : Fin 96, (coefficient s i j k:ℝ)*a i*b j
    |(normProjection s k u m v h)^2-c^2|≤1/10^18 := by
  intro a b c
  let f (i j : Fin 96) := (coefficient s i j k:ℝ)*normCell i u m*normCell j v h
  let w (i j : Fin 96) := (coefficient s i j k:ℝ)*a i*b j
  have hn := grid_pos
  have ha (i : Fin 96) : |a i|≤8 := digit_size _ _
  have hb (j : Fin 96) : |b j|≤8 := digit_size _ _
  have eps : 2/(Radial.shortGrid:ℝ)≤1 := by norm_num [Radial.shortGrid]
  have cy (j : Fin 96) : |normCell j v h|≤9 := by
    calc |normCell j v h| = |(normCell j v h-b j)+b j| := by ring_nf
         _ ≤ |normCell j v h-b j|+|b j| := abs_add_le .. 
         _ ≤ 1+8 := add_le_add ((quantization (hy j)).trans eps) (hb j)
         _ = _ := by norm_num
  have hc (i j : Fin 96) : |(coefficient s i j k:ℝ)|≤64 := by exact_mod_cast abs_coefficient s i j k
  have hw (i j : Fin 96) : |w i j|≤4096 := by
    simp only [w,abs_mul]
    exact (mul_le_mul (mul_le_mul (hc i j) (ha i) (abs_nonneg _) (by norm_num)) (hb j)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ew (i j : Fin 96) : |f i j-w i j|≤2176/(Radial.shortGrid:ℝ) := by
    have hh : f i j-w i j=(coefficient s i j k:ℝ)*((normCell i u m-a i)*normCell j v h+a i*(normCell j v h-b j)) := by
      dsimp [f,w]; ring
    rw [hh,abs_mul]
    apply (mul_le_mul (hc _ _) (abs_add_le ..) (abs_nonneg _) (by norm_num)).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul (quantization (hx i)) (cy j) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (ha i) (quantization (hy j)) (abs_nonneg _) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ)≤64)).trans
    ring_nf
    rfl
  have total {F : Fin 96 → Fin 96 → ℝ} {M : ℝ} (hh : ∀ i j, |F i j|≤M) :
      |∑ i, ∑ j, F i j|≤96^2*M := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin 96, ∑ _j : Fin 96, M := Finset.sum_le_sum
        (fun i _ => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _ => hh i j)))
      _ = _ := by simp; ring
  have hc' : |c|≤40000000 := (total hw).trans (by norm_num)
  have hh : |normProjection s k u m v h-c|≤30000000/(Radial.shortGrid:ℝ) := by
    change |(∑ i, ∑ j, f i j)-(∑ i, ∑ j, w i j)|≤_
    simp only [← Finset.sum_sub_distrib]
    apply (total ew).trans
    norm_num [Radial.shortGrid]
  let X := normProjection s k u m v h
  have hx' : |X+c|≤80000001 := by
    calc |X+c| = |(X-c)+2*c| := by ring_nf
         _ ≤ |X-c|+|2*c| := abs_add_le .. 
         _ ≤ 80000001 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; norm_num [Radial.shortGrid] at hh; dsimp [X]; linarith
  rw [show (normProjection s k u m v h)^2-c^2=(X-c)*(X+c) by dsimp [X]; ring,abs_mul]
  exact (mul_le_mul hh hx' (abs_nonneg _) (by positivity)).trans (by norm_num [Radial.shortGrid])

end Grothendieck.Harmonic
