import DiffBases.Certificate.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

open Real Set

namespace DiffBases.Certificate

noncomputable def spreadCredit (K r x : ℝ) := 2*x-4*x*sqrt x-x^2-2*K*r^2*x

private theorem spread_concave {K r : ℝ} (hK : 0 ≤ K) : ConcaveOn ℝ (Ici 0) (spreadCredit K r) := by
  have I : Convex ℝ (Ici (0:ℝ)) := convex_Ici _
  have f : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x*sqrt x) :=
    (convexOn_rpow (p:=1+1/2) (by norm_num)).congr (by
      intro x hx; change x^(1+1/2:ℝ)=x*sqrt x; rw [sqrt_eq_rpow,rpow_one_add' (show 0 ≤ x from hx) (by norm_num)])
  have H := (((ConcaveOn.smul (by norm_num : (0:ℝ) ≤ 2) (concaveOn_id I)).sub
    (ConvexOn.smul (by norm_num : (0:ℝ) ≤ 4) f)).sub (convexOn_pow (𝕜:=ℝ) 2)).sub
    (ConvexOn.smul (show 0 ≤ 2*K*r^2 by positivity) (convexOn_id I))
  apply H.congr
  intro x _
  dsimp [spreadCredit,smul_eq_mul]
  ring

private theorem dscale (n z : ℤ) : decode (n*z) = (n:ℝ)*decode z := by unfold decode; push_cast; ring
private theorem dsub (x y : ℤ) : decode (x-y)=decode x-decode y := by unfold decode; push_cast; ring
private theorem monotone_decode : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem dmin (a b : ℤ) : decode (min a b)=min (decode a) (decode b) := monotone_decode.map_min
private theorem dmax (a b : ℤ) : decode (max a b)=max (decode a) (decode b) := monotone_decode.map_max

theorem credit_sound (i : Inputs) {j : ℤ} (hj : 0 ≤ j) (hK : 0 ≤ i.curvature) :
    decode (credit i j) ≤ spreadCredit (decode i.curvature) (decode i.radius) (decode j) := by
  have hx : 0 ≤ decode j := by unfold decode unit; positivity
  have hk : 0 ≤ decode i.curvature := by unfold decode unit; positivity
  have H := (mul_le_mul_of_nonneg_left (sqrtUp_sound j hj).le hx).trans (mulUp_sound j (sqrtUp j))
  have hs : (decode i.radius)^2 ≤ decode (mulUp i.radius i.radius) := by simpa [sq] using mulUp_sound i.radius i.radius
  have hw := (mul_le_mul_of_nonneg_right hs hx).trans (mulUp_sound (mulUp i.radius i.radius) j)
  have hc := (mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*decode i.curvature by positivity)).trans
    (by simpa only [dscale,Int.cast_ofNat] using mulUp_sound (2*i.curvature) (mulUp (mulUp i.radius i.radius) j))
  unfold credit spreadCredit
  simp only [dsub,dscale,Int.cast_ofNat]
  linarith [mulUp_sound j j]

theorem spread_sound (i : Inputs) (b : Box) {x : ℝ} (hl : 0 ≤ b.xl)
    (hx : x ∈ Icc (decode b.xl) (decode b.xh)) (hK : 0 ≤ i.curvature)
    (hR : 0 ≤ 1/2-2*decode i.curvature*(decode i.radius)^2) :
    decode (max 0 (max (mul b.xl (unit/2-mulUp (2*i.curvature) (mulUp i.radius i.radius)))
      (min (credit i b.xl) (credit i b.xh)))) ≤
      max 0 (max (x/2) (2*x-4*x*sqrt x-x^2)-2*decode i.curvature*(decode i.radius)^2*x) := by
  have hxl : 0 ≤ decode b.xl := by unfold decode unit; positivity
  have hxhi := (hxl.trans hx.1).trans hx.2
  have hhi : 0 ≤ b.xh := by
    unfold decode unit at hxhi
    by_contra! h
    exact (not_lt_of_ge hxhi) (div_neg_of_neg_of_pos (by exact_mod_cast h) (by norm_num))
  have hk : 0 ≤ decode i.curvature := by unfold decode unit; positivity
  have hs : (decode i.radius)^2 ≤ decode (mulUp i.radius i.radius) := by simpa [sq] using mulUp_sound i.radius i.radius
  have hc := (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*decode i.curvature by positivity)).trans
    (by simpa only [dscale,Int.cast_ofNat] using mulUp_sound (2*i.curvature) (mulUp i.radius i.radius))
  rw [dmax,dmax,dmin,show decode 0 = 0 by norm_num [decode]]
  apply max_le_max_left
  apply max_le
  · have hh := mul_sound b.xl (unit/2-mulUp (2*i.curvature) (mulUp i.radius i.radius))
    rw [dsub,show decode (unit/2)=1/2 by norm_num [decode,unit]] at hh
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_left hc (1/2)) hxl
    have H' := mul_le_mul_of_nonneg_right hx.1 hR
    linarith [le_max_left (x/2) (2*x-4*x*sqrt x-x^2)]
  · have H := (min_le_min (credit_sound i hl hK) (credit_sound i hhi hK)).trans
      ((spread_concave (r:=decode i.radius) hk).min_le_of_mem_Icc hxl hxhi hx)
    unfold spreadCredit at H
    linarith [le_max_right (x/2) (2*x-4*x*sqrt x-x^2)]

end DiffBases.Certificate
