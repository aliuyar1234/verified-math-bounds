import Grothendieck.Lookup
import Grothendieck.LeadingBins

namespace Grothendieck.Harmonic.Leading

def axis (m : Bool) : ℕ := if m then 1 else 0
def frequency (m : Bool) : Fin 97 := ⟨48+axis m,by cases m <;> decide⟩
noncomputable def radial (i : Fin 96) (m : Bool) :=
  2*Radial.moment (edge i.castSucc) (edge i.succ) (if m then 2 else 1)

def numerator (t : Array ℤ) (s : Array ℤ) (m : Bool) : ℤ :=
  ∑ i : Fin 96, ∑ j : Fin 96, lookup t s i.val j.val (frequency m).val * tick i m*tick j (!m)

def box (num : ℤ) : Enclosure := ⟨(num:ℚ)/((denominator:ℚ)*grid^2),96^2*192/(grid:ℚ)⟩

private theorem abs_tick (i : Fin 96) (m : Bool) : |(tick i m:ℚ)/grid|≤1 := by
  have hh : ∀ i : Fin 96, ∀ m : Bool, |(tick i m:ℚ)/grid|≤1 := by decide +kernel
  exact hh i m

private theorem radial_error (i : Fin 96) (m : Bool) :
    |radial i m-((tick i m:ℝ)/grid)|≤1/(grid:ℝ) := by
  simpa only [radial,Enclosure.Contains,binValue,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_intCast]
    using binValue_contains i m

private theorem radial_product (i j : Fin 96) (m : Bool) :
    |radial i m*radial j (!m)-((tick i m:ℝ)/grid)*((tick j (!m):ℝ)/grid)|≤3/(grid:ℝ) := by
  have h := Enclosure.times_contains (binValue_contains i m) (binValue_contains j (!m))
  change |radial i m*radial j (!m)-(_ : ℚ)|≤(_ : ℚ) at h
  have h' := h
  dsimp only [Enclosure.times,binValue] at h'
  push_cast at h'
  apply h'.trans
  have hi : |(tick i m:ℝ)/grid|≤1 := by exact_mod_cast abs_tick i m
  have hj : |(tick j (!m):ℝ)/grid|≤1 := by exact_mod_cast abs_tick j (!m)
  have hg : (0:ℝ)<grid := by norm_num [grid]
  have hg' : 1/(grid:ℝ)≤1 := by norm_num [grid]
  calc
    _ ≤ 1*(1/(grid:ℝ))+(1/(grid:ℝ))*(1+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hi (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hj hg') (by positivity))
    _ = _ := by ring

private theorem expanded (s : Array ℤ) (m : Bool) : binProjection s 0 (axis m) 0 (axis (!m))=
    ∑ i : Fin 96, ∑ j : Fin 96, (coefficient s i j (frequency m):ℝ)*(radial i m*radial j (!m)) := by
  unfold binProjection
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem (frequency m) (Finset.mem_univ _)]
  · cases m <;> simp [frequency,axis,mode,binMoment,wickCell,wickWeight,radial]
  · intro l _ hl
    have hh : mode l+0-axis m≠0 := by
      intro hh
      apply hl
      apply Fin.ext
      change l.val=48+axis m
      unfold mode at hh
      omega
    have hh' : mode l-(axis m:ℤ)≠0 := by simpa only [add_zero] using hh
    simp [binMoment,hh']

theorem projection_box (s : Array ℤ) (m : Bool) :
    (box (numerator directionTable s m)).Contains (binProjection s 0 (axis m) 0 (axis (!m))) := by
  rw [expanded]
  let term (i j : Fin 96) := (coefficient s i j (frequency m):ℝ)*(radial i m*radial j (!m))
  let cent (i j : Fin 96) := (coefficient s i j (frequency m):ℝ)*(((tick i m:ℝ)/grid)*((tick j (!m):ℝ)/grid))
  have hg : (grid:ℝ)≠0 := by norm_num [grid]
  have hd : (denominator:ℝ)≠0 := by norm_num [denominator,scale]
  have he (i j : Fin 96) : (lookup directionTable s i.val j.val (frequency m).val * tick i m*tick j (!m):ℤ) =
      (denominator:ℝ)*grid^2*cent i j := by
    dsimp [cent]
    rw [← lookup_coefficient]
    push_cast
    field_simp
  have hc : ((box (numerator directionTable s m)).center:ℝ)=∑ i, ∑ j, cent i j := by
    dsimp only [box,numerator]
    push_cast
    apply (div_eq_iff (mul_ne_zero hd (pow_ne_zero _ hg))).2
    rw [mul_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Int.cast_mul] using he i j
  have err (i j : Fin 96) : |term i j-cent i j|≤192/(grid:ℝ) := by
    dsimp [term,cent]
    rw [← mul_sub,abs_mul]
    have h : |(coefficient s i j (frequency m):ℝ)|≤64 := by exact_mod_cast abs_coefficient s i j (frequency m)
    have h' := mul_le_mul h (radial_product i j m) (abs_nonneg _) (by norm_num)
    exact h'.trans_eq (by ring)
  unfold Enclosure.Contains
  rw [hc]
  change |(∑ i, ∑ j, term i j)-(∑ i, ∑ j, cent i j)|≤_
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 96, ∑ j : Fin 96, 192/(grid:ℝ) := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _ => err i j))
    _ = _ := by norm_num [box,grid]

end Grothendieck.Harmonic.Leading
