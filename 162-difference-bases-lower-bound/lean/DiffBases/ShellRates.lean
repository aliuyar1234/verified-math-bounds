import DiffBases.Certificate.Bounds
import DiffBases.PhysicalArc
import DiffBases.ShellCover

open Real

namespace DiffBases.Certificate

private theorem fixed_add (a b : ℤ) : decode (a+b)=decode a+decode b := by unfold decode; push_cast; ring
private theorem dunit : decode unit=1 := by norm_num [decode,unit]
private theorem monotone_d : Monotone decode := by
  intro a b h; unfold decode unit; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

/-- A single transition shell uses the better of two bounds. The clipped
quadratic window and the excess spill share the same lag deficit. -/
theorem shell_rate (r u e cap dl ar : ℤ) {loss spill cost : ℝ} (he : 0 < e) (hcap : spill ≤ decode cap)
    (hspill : 0 ≤ spill) (hloss : 0 ≤ loss) (hclip : loss ≤ 1) (hq : loss ≤ (decode u)^2/(decode r)^2)
    (hr2 : 0 < mul r r) (hd : 0 < dl) (hl : decode dl ≤ cost)
    (hcos : loss ≤ decode ar*cost) :
    let extra := divUp cap e
    let a := divUp (min unit (divUp (mulUp u u) (mul r r))+extra) dl
    let b := ar+divUp extra dl
    loss+spill/decode e ≤ decode (min a b)*cost := by
  let extra := divUp cap e
  have he' := (decoded_pos_iff _).mpr he
  have hd' := (decoded_pos_iff _).mpr hd
  have hR := (decoded_pos_iff _).mpr hr2
  have U : (decode u)^2 ≤ decode (mulUp u u) := by simpa [sq] using mulUp_sound u u
  have R : decode (mul r r) ≤ (decode r)^2 := by simpa [sq] using mul_sound r r
  have hQ := hq.trans ((div_le_div_of_nonneg_left (sq_nonneg _) hR R).trans
    ((div_le_div_of_nonneg_right U hR.le).trans (divUp_sound _ _ hr2)))
  have hsp : spill/decode e ≤ decode extra := (div_le_div_of_nonneg_right hcap he'.le).trans (divUp_sound _ _ he)
  have hc : 0 < cost := hd'.trans_le hl
  have hsum : 0 ≤ loss+spill/decode e := add_nonneg hloss (div_nonneg hspill he'.le)
  have hm : loss ≤ decode (min unit (divUp (mulUp u u) (mul r r))) := by
    rw [monotone_d.map_min,dunit]; exact le_min hclip hQ
  have ratio := (div_le_div_of_nonneg_left hsum hd' hl).trans (div_le_div_of_nonneg_right (add_le_add hm hsp) hd'.le)
  have A := ratio.trans (by simpa only [fixed_add] using divUp_sound (min unit (divUp (mulUp u u) (mul r r))+extra) dl hd)
  have hratio := (div_le_div_of_nonneg_left (div_nonneg hspill he'.le) hd' hl).trans
    ((div_le_div_of_nonneg_right hsp hd'.le).trans (divUp_sound extra dl hd))
  dsimp only
  rw [monotone_d.map_min,min_mul_of_nonneg _ _ hc.le]
  apply le_min ((div_le_iff₀ hc).mp A)
  rw [fixed_add,add_mul]
  exact add_le_add hcos ((div_le_iff₀ hc).mp hratio)

/-- Beyond the final shell, the window loss is bounded by one and the far
potential pays for the outer spill. -/
theorem tail_rate (e cap dl : ℤ) {loss spill cost : ℝ} (he : 0 < e) (hcap : spill ≤ decode cap)
    (hspill : 0 ≤ spill) (hloss : 0 ≤ loss) (hclip : loss ≤ 1)
    (hd : 0 < dl) (hl : decode dl ≤ cost) :
    loss+spill/decode e ≤ decode (divUp (unit+divUp cap e) dl)*cost := by
  have he' := (decoded_pos_iff _).mpr he
  have hd' := (decoded_pos_iff _).mpr hd
  have hc := hd'.trans_le hl
  have hs := (div_le_div_of_nonneg_right hcap he'.le).trans (divUp_sound _ _ he)
  apply (div_le_iff₀ hc).mp
  apply (div_le_div_of_nonneg_left (add_nonneg hloss (div_nonneg hspill he'.le)) hd' hl).trans
  apply le_trans _ (divUp_sound _ _ hd)
  rw [fixed_add,dunit]
  exact div_le_div_of_nonneg_right (add_le_add hclip hs) hd'.le

end DiffBases.Certificate
