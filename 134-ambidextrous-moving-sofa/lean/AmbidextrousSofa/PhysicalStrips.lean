import AmbidextrousSofa.PhysicalCells
import AmbidextrousSofa.Schedule

namespace AmbidextrousSofa
open Set MeasureTheory Real unitInterval Schedule

structure CellStrip (s : Set Plane) (z lo hi thickness : ℝ) : Prop where
  fits : ∃ b k : ℝ, b ∈ Icc (-2) 2 ∧ k ∈ Icc lo hi ∧
    ∀ p ∈ s, b+k*p.1 ≤ p.2 ∧ p.2 ≤ b+k*p.1+z*thickness

/-- After normalization, the minimum intercept tightens any containing strip while
preserving its slope and keeping its intercept in the permitted box. -/
theorem normalized_strip {S : Set Plane} (o : Plane) {z a v H k lo hi thickness : ℝ}
    (bs : Slices.SliceBody (normalized S o z) z) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0<v)
    (coef : k= -a/v) (sk : k ∈ Icc lo hi) (kb : k ≤ 1)
    (thick : 1/v ≤ thickness) (src : ∀ p ∈ S, a*p.1+v*p.2 ∈ Icc H (H+1)) :
    CellStrip (normalized S o z) z lo hi thickness := by
  let s := normalized S o z
  let b := support s (-k)
  obtain ⟨q,hq,eq⟩ := support_attained bs.compact bs.nonempty (-k)
  have bd (p : Plane) (hp : p ∈ s) :
      z*(H-a*o.1-v*o.2)/v ≤ p.2-k*p.1 ∧ p.2-k*p.1 ≤ z*(H-a*o.1-v*o.2)/v+z/v := by
    obtain ⟨p,hp,rfl⟩ := hp
    obtain ⟨ha,hb⟩ := src p hp
    have e : (z • (p-o)).2-k*(z • (p-o)).1=(z*(a*p.1+v*p.2-a*o.1-v*o.2))/v := by
      change z*(p.2-o.2)-k*(z*(p.1-o.1))=_
      rw [coef]
      field_simp
      ring
    rw [e]
    constructor
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hz) hv.le
    · rw [← add_div]
      apply div_le_div_of_nonneg_right _ hv.le
      linarith only [mul_le_mul_of_nonneg_left hb hz]
  have supportle (p : Plane) (hp : p ∈ s) : b ≤ p.2-k*p.1 := by
    simpa [b,sub_eq_add_neg] using support_le bs.compact (-k) hp
  have bvalue : b=q.2-k*q.1 := by simpa [b,sub_eq_add_neg] using eq.symm
  have qx : q.1 ∈ Icc 0 1 := bs.proj ▸ mem_image_of_mem Prod.fst hq
  have bk : -2 ≤ b := by
    rw [bvalue]
    linarith [(bs.box q hq).1,mul_le_mul_of_nonneg_right kb qx.1,qx.2]
  obtain ⟨⟨x,y⟩,hp,hx⟩ := bs.proj.symm ▸ (show (0:ℝ) ∈ Icc 0 1 by simp)
  change x=0 at hx
  subst x
  have bupper := supportle _ hp
  change b ≤ y-k*0 at bupper
  refine ⟨b,k,⟨bk,by linarith [(bs.box _ hp).2]⟩,sk,?_⟩
  intro p hp
  constructor
  · linarith [supportle p hp]
  · have hh := (bd p hp).2
    have hh' := (bd q hq).1
    have hth := mul_le_mul_of_nonneg_left thick hz
    rw [mul_one_div] at hth
    linarith only [hh,hh',hth,bvalue]

private theorem angle_bound (k : Fin 8) : Schedule.angle (cut k) ≤ π/4 := by
  have hh : ∀ i : Fin 8, cut i≤17 := by decide +kernel
  exact (angle_mono (hh k)).trans angle17_le_quarter

noncomputable def slopeAt (k : Fin 8) := (si (cut k):ℝ)/co (cut k)
noncomputable def inverseCosAt (k : Fin 8) := 1/(co (cut k):ℝ)
private theorem tan_at (k : Fin 8) : tan (Schedule.angle (cut k))=slopeAt k := by
  rw [tan_eq_sin_div_cos,angle_sin,angle_cos,slopeAt]

private theorem parameter_bounds {lo hi : Fin 8} {a : ℝ}
    (ha : a ∈ Icc (Schedule.angle (cut lo)) (Schedule.angle (cut hi))) :
    0<cos a ∧ tan a ∈ Icc (slopeAt lo) (slopeAt hi) ∧ tan a ≤ 1 ∧ 0 ≤ tan a ∧ 1/cos a ≤ inverseCosAt hi := by
  have low := angle_range (cut lo)
  have high := angle_range (cut hi)
  have h₀ : 0<a := low.1.trans_le ha.1
  have h₁ := ha.2.trans_lt high.2
  have aa : a ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],h₁⟩
  have al : Schedule.angle (cut lo) ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos,low.1],low.2⟩
  have ah : Schedule.angle (cut hi) ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos,high.1],high.2⟩
  have cpos := cos_pos_of_mem_Ioo aa
  have cc := strictAntiOn_cos.antitoneOn (show a ∈ Icc 0 π from ⟨h₀.le,by linarith [pi_pos]⟩)
    (show Schedule.angle (cut hi) ∈ Icc 0 π from ⟨high.1.le,by linarith [pi_pos,high.2]⟩) ha.2
  refine ⟨cpos,⟨(tan_at lo) ▸ strictMonoOn_tan.monotoneOn al aa ha.1,
    (tan_at hi) ▸ strictMonoOn_tan.monotoneOn aa ah ha.2⟩,?_,(tan_pos_of_pos_of_lt_pi_div_two h₀ h₁).le,?_⟩
  · rw [← tan_pi_div_four]
    exact strictMonoOn_tan.monotoneOn aa ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ (ha.2.trans (angle_bound hi))
  · unfold inverseCosAt
    rw [← angle_cos]
    exact one_div_le_one_div_of_le (cos_pos_of_mem_Ioo ah) cc

theorem middle_cell_strip {S : Set Plane} {m : Motion} {gap z : ℝ} (o : Plane)
    (bs : Slices.SliceBody (normalized S o z) z) (hz : 0≤z) (hz' : z≤1)
    {mid exit : Fin 8} {u w : I} (hc : OrientationCase m S gap mid exit u w)
    (prev : Fin 8) (hp : prev<mid) :
    CellStrip (normalized S o z) z (slopeAt prev) (slopeAt mid) (inverseCosAt mid) := by
  let t := if m.angle u ≤ m.angle w then u else w
  have hm : t ∈ m.Times S middleStrip := by dsimp [t];split <;> first | exact hc.mid₁ | exact hc.mid₂
  have ha : m.angle t=min (m.angle u) (m.angle w) := by
    dsimp [t];split <;> rename_i hh
    · exact (min_eq_left hh).symm
    · exact (min_eq_right (le_of_not_ge hh)).symm
  let a := π/2-m.angle t
  have hb : a ∈ Icc (Schedule.angle (cut prev)) (Schedule.angle (cut mid)) := by
    dsimp [a]
    rw [ha]
    constructor <;> linarith [hc.middle_lower,hc.middle_earlier prev hp]
  obtain ⟨cp,bk,kb,_,tv⟩ := parameter_bounds hb
  apply normalized_strip o bs hz hz' cp (a:= -sin a) (H:= (m.shift t).1-1)
    (k:=tan a) (by rw [neg_neg,tan_eq_sin_div_cos]) bk kb tv
  intro p hp
  have hm' := hm p hp
  change 0 ≤ (m.atTime t p).1 ∧ (m.atTime t p).1 ≤ 1 at hm'
  simp only [Motion.atTime,place] at hm'
  dsimp only [a]
  rw [sin_pi_div_two_sub,cos_pi_div_two_sub]
  exact ⟨by linarith [hm'.2],by linarith [hm'.1]⟩

theorem exit_cell_strip {S : Set Plane} {m : Motion} {gap z : ℝ} (o : Plane)
    (bs : Slices.SliceBody (normalized S o z) z) (hz : 0≤z) (hz' : z≤1)
    (move : AdmitsMotion S gap m)
    {mid exit : Fin 8} {u w : I} (hc : OrientationCase m S gap mid exit u w)
    (prev : Fin 8) (hp : prev<exit) :
    CellStrip (normalized S o z) z (-(slopeAt exit)) (-(slopeAt prev)) (inverseCosAt exit) := by
  let a := m.angle 1
  obtain ⟨cp,bk,_,kb,tv⟩ := parameter_bounds (Set.mem_Icc.mpr ⟨(hc.exit_earlier prev hp).le,hc.exit_upper⟩)
  apply normalized_strip o bs hz hz' cp (a:=sin a) (H:=gap-(m.shift 1).2) (k:= -tan a)
    (by rw [tan_eq_sin_div_cos,neg_div]) ⟨neg_le_neg bk.2,neg_le_neg bk.1⟩ (by linarith) tv
  intro p hp
  have he := (move.exits p hp).2
  change gap ≤ (m.atTime 1 p).2 ∧ (m.atTime 1 p).2 ≤ gap+1 at he
  simp only [Motion.atTime,place] at he
  exact ⟨by dsimp only [a];linarith [he.1],by dsimp only [a];linarith [he.2]⟩

end AmbidextrousSofa
