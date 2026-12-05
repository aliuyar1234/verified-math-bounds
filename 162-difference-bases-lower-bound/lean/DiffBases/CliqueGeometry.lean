import DiffBases.PeakInputs
import DiffBases.Pruning

open Real Finset

namespace DiffBases

/-- Centering subtracts an integer period, so the centered absolute distance
is at most that of any specified representative of the same point. -/
theorem centered_le_lift (L c x : ℝ) (k : ℤ) :
    |centeredCoordinate L c x| ≤ |x-c-(k:ℝ)*L| := by
  let z := x-c-k*L
  have H : ‖(z:AddCircle L)‖ ≤ |z| := QuotientAddGroup.norm_mk_le_norm
  have hz : (z:AddCircle L) = ((x-c:ℝ):AddCircle L) := by
    unfold z; rw [← zsmul_eq_mul,AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero,sub_zero]
  rw [hz,AddCircle.norm_eq] at H
  exact H

/-- One translate of the chosen circle center lies within half a period of the
midpoint of a terminal clique. Every positive-weight site uses this same translate. -/
theorem clique_midpoint_lift {n : ℕ} {x w : Fin n → ℝ} (h : CliqueLaw x w) {L : ℝ} (hL : 0 < L)
    (c : ℝ) : ∃ k : ℤ, ∀ i, w i ≠ 0 → |x i-(c+k*L)| ≤ 1/2+L/2 := by
  classical
  let S := univ.filter (fun i ↦ w i ≠ 0)
  have hn : S.Nonempty := by
    by_contra! hh
    have H := h.2.1
    have hz (i : Fin n) : w i = 0 := by
      by_contra hw
      have hin : i ∈ S := mem_filter.mpr ⟨mem_univ _,hw⟩
      simp [hh] at hin
    simp [hz] at H
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image x hn
  obtain ⟨b,hb,hmax⟩ := S.exists_max_image x hn
  have dist := h.2.2 b a (mem_filter.mp hb).2 (mem_filter.mp ha).2
  let m := (x a+x b)/2
  let k := round (L⁻¹*(m-c))
  have hm := centeredCoordinate_abs hL c m
  refine ⟨k,?_⟩
  intro i hi
  have hS : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have ha' := hmin i hS
  have hb' := hmax i hS
  have h1 : |x i-m| ≤ 1/2 := by
    dsimp [m]; rw [abs_le]
    constructor <;> linarith [(abs_le.mp dist).2]
  have h2 : |m-(c+k*L)| ≤ L/2 := by
    convert hm using 1
    unfold centeredCoordinate k
    congr 1; ring
  have ht := (abs_add_le (x i-m) (m-(c+k*L))).trans (add_le_add h1 h2)
  simpa only [sub_add_sub_cancel] using ht

theorem same_seed_coordinate {L c x s : ℝ} {k : ℤ} (hL : 0 < L)
    (hx : |x-(c+k*L)| ≤ 1201/1000) (hs : |centeredCoordinate L c x| ≤ s)
    (hgap : 1201/1000+s < L) : x-(c+k*L) = centeredCoordinate L c x := by
  let j := round (L⁻¹*(x-c))-k
  have eqn : x-(c+k*L)-centeredCoordinate L c x = (j:ℝ)*L := by
    unfold j centeredCoordinate; push_cast; ring
  have H := (abs_sub (x-(c+k*L)) (centeredCoordinate L c x)).trans (add_le_add hx hs)
  rw [eqn,abs_mul,abs_of_pos hL] at H
  have hj : j=0 := by
    by_contra hh
    have hn : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| by have h := abs_pos.mpr hh; omega)
    linarith [mul_le_mul_of_nonneg_right hn hL.le]
  rw [hj,Int.cast_zero,zero_mul] at eqn
  linarith

theorem overlap_lift_band {L c x ρ : ℝ} {k : ℤ} (hL : 1398/1000 < L)
    (hρ : ρ ≤ 15/1000) (hx : |x-(c+k*L)| ≤ 1201/1000)
    (hJ : L-1-ρ ≤ |centeredCoordinate L c x|) :
    383/1000 ≤ |x-(c+k*L)| ∧ |x-(c+k*L)| ≤ 1015/1000 := by
  let y := x-(c+k*L)
  have h0 := centered_le_lift L c x k
  rw [show x-c-(k:ℝ)*L=y by dsimp [y]; ring] at h0
  have hp := centered_le_lift L c x (k+1)
  have hm := centered_le_lift L c x (k-1)
  rw [show x-c-((k+1:ℤ):ℝ)*L=y-L by dsimp [y]; push_cast; ring] at hp
  rw [show x-c-((k-1:ℤ):ℝ)*L=y+L by dsimp [y]; push_cast; ring] at hm
  change 383/1000 ≤ |y| ∧ |y| ≤ 1015/1000
  change |y| ≤ 1201/1000 at hx
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [abs_of_nonpos (by linarith : y-L≤0)] at hp
  rw [abs_of_nonneg (by linarith : 0≤y+L)] at hm
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end DiffBases
