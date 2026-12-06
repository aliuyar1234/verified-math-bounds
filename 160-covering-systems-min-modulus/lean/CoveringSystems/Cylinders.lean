import CoveringSystems.Residues

namespace CoveringSystems.ResidueStage

private theorem same_slot {h stride s i j : Nat} {r : Int} (cop : h.Coprime stride)
    (hi : Hits (h,r) (s+stride*i)) (hj : Hits (h,r) (s+stride*j)) (he : i / h = j / h) : i = j := by
  have hd := Int.dvd_sub hi hj
  change (h : Int) ∣ ((s+stride*i : Nat)-r) - ((s+stride*j : Nat)-r) at hd
  have eq : ((s+stride*i : Nat)-r) - ((s+stride*j : Nat)-r) = (stride : Int)*((i : Int)-j) := by
    simp; grind
  rw [eq, Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  have hc : (h : Int) ∣ (i : Int)-j := by
    apply Int.ofNat_dvd_left.mpr
    exact cop.dvd_of_dvd_mul_left hd
  have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hc)
  simp only [← Int.natCast_emod, Int.ofNat_inj] at hm
  have h1 := Nat.mod_add_div i h
  rw [hm, he, Nat.mod_add_div] at h1
  exact h1.symm

private theorem nodup_map_on (xs : List α) (hd : xs.Nodup) {f : α → β}
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rcases List.nodup_cons.mp hd with ⟨hi,hx⟩
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hx (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))⟩
    intro hh
    obtain ⟨j,hj,hij⟩ := List.mem_map.mp hh
    exact hi (inj j (by simp [hj]) i (by simp) hij ▸ hj)

/-- One congruence hits at most one slot per complete block of `h` choices in a fibre. -/
theorem cylinder_count {h stride w : Nat} (hh : 0 < h) (cop : h.Coprime stride) (hw : h ∣ w)
    (s : Nat) (r : Int) : (List.range w).countP (fun i => decide (Hits (h,r) (s+stride*i))) ≤ w/h := by
  let xs := (List.range w).filter (fun i => decide (Hits (h,r) (s+stride*i)))
  have hd : (xs.map (· / h)).Nodup := nodup_map_on xs (List.nodup_range.filter _) (by
    intro i hi j hj he
    exact same_slot cop (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2) he)
  have hs : xs.map (· / h) ⊆ List.range (w/h) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    apply List.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hh).mpr
    rw [Nat.div_mul_cancel hw]
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  simpa [xs, List.countP_eq_length_filter] using hd.length_le_of_subset hs

private theorem uniform_flag (xs : List α) (f : α → β) (g : β → Bool) (k : Rat) :
    mass (xs.map (fun x => (f x,k))) (fun y => flag (g y)) = (xs.countP (fun x => g (f x)) : Rat) * k := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [List.map_cons, mass, List.countP_cons, ih]
    cases h : g (f x) <;> simp [flag] <;> grind

theorem uniform_cylinder (b : ResidueStage) {h stride : Nat} (hh : 0 < h)
    (cop : h.Coprime stride) (hw : h ∣ b.width) (s : Nat) (r : Int) :
    (h : Rat) * mass (b.fibre stride s) (fun t => flag (decide (Hits (h,r) t))) ≤ 1 := by
  have hc := cylinder_count hh cop hw s r
  obtain ⟨m, hw'⟩ := hw
  rw [fibre, uniform_flag]
  let C := (List.range b.width).countP (fun i => decide (Hits (h,r) (s+stride*i)))
  have ha : C ≤ m := by simpa [C, hw', Nat.mul_div_cancel_left _ hh] using hc
  have he : (h : Rat)*(m : Rat) = (b.width : Rat) := by rw [hw', Rat.natCast_mul]
  have hz : (0 : Rat) < b.width := Rat.natCast_pos.mpr b.positive
  have hc' := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ha) (Rat.natCast_nonneg (a := h))
  rw [he] at hc'
  have hs := Rat.mul_le_mul_of_nonneg_right hc' (Rat.le_of_lt (Rat.inv_pos.mpr hz))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hz)] at hs
  change (h : Rat)*((C : Rat)*(b.width : Rat)⁻¹) ≤ 1
  simpa only [Rat.mul_assoc] using hs

/-- Upper probability of any residue cylinder under the distorted measure, with the
local density bound common to all the cylinders in this coordinate. -/
theorem cylinder_probability (b : ResidueStage) {h stride : Nat} (hh : 0 < h)
    (cop : h.Coprime stride) (hw : h ∣ b.width) (s : Nat) (r : Int) :
    (h : Rat) * (b.step stride).average s (fun t => flag (decide (Hits (h,r) t))) ≤
      Fibre.goodDensity b.δ ((b.step stride).load s) := by
  let g := fun t => decide (Hits (h,r) t)
  let cap := Fibre.goodDensity b.δ ((b.step stride).load s)
  have hm : (b.step stride).average s (fun t => flag (g t)) ≤
      mass (b.fibre stride s) (fun t => flag (g t)) * cap := by
    rw [← mass_mul_right]
    apply mass_mono ((b.step stride).positive s)
    intro t
    have hb := Fibre.density_bounds (α := (b.step stride).load s) b.δNonneg b.δLt
    have htilt : (b.step stride).tilt s t ≤ cap := by
      change (if (b.step stride).hit s t then _ else _) ≤ _
      split <;> first | exact hb.2.1 | exact Rat.le_refl
    apply Rat.mul_le_mul_of_nonneg_left htilt
    change 0 ≤ flag (g t)
    cases g t <;> decide
  have hcap : 0 ≤ cap := by
    have hb := Fibre.density_bounds (α := (b.step stride).load s) b.δNonneg b.δLt
    exact Rat.le_trans hb.1 hb.2.1
  have hc := cylinder_count hh cop hw s r
  obtain ⟨m, hw'⟩ := hw
  let count := (List.range b.width).countP (fun i => g (s+stride*i))
  have ha : count ≤ m := by simpa [count, g, hw', Nat.mul_div_cancel_left _ hh] using hc
  change _ ≤ mass ((List.range _).map _) _ * cap at hm
  rw [uniform_flag] at hm
  change _ ≤ ((count : Rat) * (b.width : Rat)⁻¹) * cap at hm
  have he : (h : Rat)*(m : Rat) = (b.width : Rat) := by rw [hw', Rat.natCast_mul]
  have hz : (0 : Rat) < b.width := Rat.natCast_pos.mpr b.positive
  have hc' := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ha) (Rat.natCast_nonneg (a := h))
  rw [he] at hc'
  have hw1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hz)
  have hs := Rat.mul_le_mul_of_nonneg_right hc' (Rat.le_of_lt (Rat.inv_pos.mpr hz))
  have hb := Rat.mul_le_mul_of_nonneg_right hs hcap
  have htop := Rat.mul_le_mul_of_nonneg_left hm (Rat.natCast_nonneg (a := h))
  rw [hw1, Rat.one_mul] at hb
  exact Rat.le_trans htop (by simpa only [Rat.mul_assoc] using hb)

end CoveringSystems.ResidueStage
