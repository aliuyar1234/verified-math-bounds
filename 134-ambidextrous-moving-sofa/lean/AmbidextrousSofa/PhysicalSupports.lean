import AmbidextrousSofa.PhysicalCells

namespace AmbidextrousSofa
open Set

theorem support_three {s : Set Plane} (hc : IsCompact s) (hn : s.Nonempty)
    {t u v : ℝ} (h₁ : t<u) (h₂ : u<v) :
    (v-u)*support s t+(u-t)*support s v ≤ (v-t)*support s u := by
  let a := (v-u)/(v-t)
  let b := (u-t)/(v-t)
  have hp := sub_pos.mpr (h₁.trans h₂)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂.le) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₁.le) hp.le
  have hsum : a+b=1 := by dsimp [a,b];field_simp;ring
  have hu : a*t+b*v=u := by dsimp [a,b];field_simp;ring
  have hh := support_concave (t:=t) (u:=v) hc hn ha hb hsum
  rw [hu] at hh
  have he := mul_le_mul_of_nonneg_left hh hp.le
  dsimp [a,b] at he
  field_simp [hp.ne'] at he
  nlinarith only [he]

namespace Slices

theorem SliceBody.nonneg_support {s z} (b : SliceBody s z) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ support s t := by
  obtain ⟨p,hp,he⟩ := support_attained b.compact b.nonempty t
  have hx : p.1 ∈ Icc 0 1 := b.proj ▸ mem_image_of_mem Prod.fst hp
  rw [← he]
  exact add_nonneg (b.box _ hp).1 (mul_nonneg ht hx.1)

theorem SliceBody.support_upper {s z} (b : SliceBody s z) (t : ℝ) : support s t ≤ z := by
  obtain ⟨⟨x,y⟩,hp,hx⟩ := b.proj.symm ▸ (show (0:ℝ) ∈ Icc 0 1 by simp)
  change x=0 at hx
  subst x
  have h := support_le b.compact t hp
  simpa using h.trans (by simpa using (b.box _ hp).2 : (0,y).2+t*(0,y).1 ≤ z)

theorem SliceBody.flipX_body {s z} (b : SliceBody s z) : SliceBody (flipX '' s) z := by
  refine ⟨b.compact.image (by unfold flipX;fun_prop),?_,?_⟩
  · ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have hh : p.1 ∈ Icc 0 1 := b.proj ▸ mem_image_of_mem Prod.fst hp
      change 0 ≤ 1-p.1 ∧ 1-p.1 ≤ 1
      constructor <;> linarith [hh.1,hh.2]
    · intro hx
      have hh : 1-x ∈ Icc 0 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      obtain ⟨p,hp,he⟩ := b.proj.symm ▸ hh
      refine ⟨_,mem_image_of_mem flipX hp,?_⟩
      change 1-p.1=x
      linarith
  · rintro _ ⟨p,hp,rfl⟩
    exact b.box p hp

theorem SliceBody.wall_bounds {s z} (b : SliceBody s z) {c sn : ℝ} (hc : 0<c) (hs : 0<sn) :
    leftWall s c sn ∈ Icc 0 (c*z) ∧ rightWall s c sn ∈ Icc 0 (sn*z) := by
  have h₁ := b.nonneg_support (div_nonneg hs.le hc.le)
  have h₂ := b.flipX_body.nonneg_support (div_nonneg hc.le hs.le)
  rw [leftWall_eq_support b.compact b.nonempty hc,rightWall_eq_reflected,
    leftWall_eq_support b.flipX_body.compact b.flipX_body.nonempty hs]
  exact ⟨⟨mul_nonneg hc.le h₁,mul_le_mul_of_nonneg_left (b.support_upper _) hc.le⟩,
    ⟨mul_nonneg hs.le h₂,mul_le_mul_of_nonneg_left (b.flipX_body.support_upper _) hs.le⟩⟩

theorem initial_aperture {z c s P Q : ℝ} (hc : 0<c) (hs : 0<s)
    (hz : z ∈ Icc (1/5:ℝ) (61/100)) (hp : P ∈ Icc 0 (c*z)) (hq : Q ∈ Icc 0 (s*z)) :
    c^2+(s-c)*z+s*P-c*Q ∈
      Icc (c^2+min ((s-c-c*s)/5) ((61/100)*(s-c-c*s)))
        (c^2+max ((s-c+c*s)/5) ((61/100)*(s-c+c*s))) := by
  have lo : (s-c-c*s)*z ≤ (s-c)*z+s*P-c*Q := by nlinarith only [mul_nonneg hs.le hp.1,mul_le_mul_of_nonneg_left hq.2 hc.le]
  have hi : (s-c)*z+s*P-c*Q ≤ (s-c+c*s)*z := by nlinarith only [mul_nonneg hc.le hq.1,mul_le_mul_of_nonneg_left hp.2 hs.le]
  rw [show c^2+(s-c)*z+s*P-c*Q=c^2+((s-c)*z+s*P-c*Q) by ring]
  constructor
  · rcases le_total 0 (s-c-c*s) with h | h
    · apply (add_le_add_right ((min_le_left ..).trans ?_) _).trans (add_le_add_right lo _)
      linarith only [mul_le_mul_of_nonneg_left hz.1 h]
    · apply (add_le_add_right ((min_le_right ..).trans ?_) _).trans (add_le_add_right lo _)
      linarith only [mul_le_mul_of_nonpos_left hz.2 h]
  · rcases le_total 0 (s-c+c*s) with h | h
    · apply (add_le_add_right hi _).trans (add_le_add_right (le_trans ?_ (le_max_right ..)) _)
      linarith only [mul_le_mul_of_nonneg_left hz.2 h]
    · apply (add_le_add_right hi _).trans (add_le_add_right (le_trans ?_ (le_max_left ..)) _)
      linarith only [mul_le_mul_of_nonpos_left hz.1 h]

end Slices
end AmbidextrousSofa
