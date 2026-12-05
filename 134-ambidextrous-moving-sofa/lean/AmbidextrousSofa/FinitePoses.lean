import Mathlib.Data.Fin.Rev
import AmbidextrousSofa.Normalize
import AmbidextrousSofa.CrossStrips

namespace AmbidextrousSofa
open Set unitInterval MeasureTheory Real Schedule

structure FinitePoses (S s : Set Plane) (mid exit : Fin 8) (z : ℝ) : Prop where
  compact : IsCompact s
  connected : IsConnected s
  horizontal : Prod.fst '' s = Icc 0 1
  vertical : ∀ p ∈ s, p.2 ∈ Icc 0 z
  scale : z ∈ Icc (1/5 : ℝ) (61/100)
  area : volume s = ENNReal.ofReal (z^2)*volume S
  first : ∀ k ≤ (cut mid).rev, UpwardPose s (co k) (si k) z
  second : ∀ k, cut mid ≤ k → k ≤ (cut exit).rev →
    UpwardPose (flipY z '' s) (co k) (si k) z

theorem Motion.to_finite_poses_witness {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {m : Motion} (moving : AdmitsMotion S g m)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (mid exit : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (mid,exit) = false ∧
      (∃ (o : Plane) (u v : I), s=normalized S o z ∧ OrientationCase m S g mid exit u v) ∧
      FinitePoses S s mid exit z := by
  obtain ⟨a,d,proj,hlo,_,hz⟩ := m.width_box moving compact connected large
  let z := 1/d
  let o : Plane := (a,-(m.shift 0).2)
  have hd : 0 < d := lt_of_lt_of_le (by norm_num [screeningThreshold]) hlo
  have hzp : 0 < z := one_div_pos.mpr hd
  obtain ⟨mid,exit,u,v,hcase⟩ := m.orientation_cases moving compact large
  refine ⟨mid,exit,normalized S o z,z,m.case_survives moving large hcase,⟨o,u,v,rfl,hcase⟩,
    normalized_compact compact ..,normalized_connected connected ..,?_,?_,hz,normalized_area ..,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have hh : p.1 ∈ Icc a (a+d) := proj ▸ mem_image_of_mem Prod.fst hp
      change 0 ≤ z*(p.1-a) ∧ z*(p.1-a) ≤ 1
      refine ⟨mul_nonneg hzp.le (sub_nonneg.mpr hh.1),?_⟩
      dsimp [z]
      rw [one_div, ← div_eq_inv_mul, div_le_one hd]
      linarith [hh.2]
    · intro hx
      have hp : a+d*x ∈ Prod.fst '' S := by
        rw [proj]
        exact ⟨by linarith [mul_nonneg hd.le hx.1],by nlinarith [mul_le_mul_of_nonneg_left hx.2 hd.le]⟩
      obtain ⟨p,hp,he⟩ := hp
      refine ⟨_,⟨p,hp,rfl⟩,?_⟩
      change 1/d*(p.1-a) = x
      rw [he]
      field_simp
      ring
  · rintro _ ⟨p,hp,rfl⟩
    have hh := m.entry_strip moving p hp
    change 0 ≤ z*(p.2-(-(m.shift 0).2)) ∧ z*(p.2-(-(m.shift 0).2)) ≤ z
    refine ⟨mul_nonneg hzp.le (sub_nonneg.mpr hh.1),?_⟩
    exact (mul_le_mul_of_nonneg_left (by linarith [hh.2] : p.2-(-(m.shift 0).2) ≤ 1) hzp.le).trans_eq (mul_one _)
  · intro k hk
    obtain ⟨t,ht,he⟩ := hcase.first_poses k hk
    have pose := normalize_first (θ:=m.angle t) (v:=m.shift t) ht o hzp.le
    simpa only [he,angle_cos,angle_sin] using pose
  · intro k hlo hhi
    obtain ⟨t,ht,he⟩ := hcase.second_poses k.rev (Fin.le_rev_iff.mpr hhi) (Fin.rev_le_rev.mpr hlo)
    have pose := normalize_second (θ:=m.angle t) (v:=m.shift t) ht o hzp.le
    rw [he,angle_rev,sin_pi_div_two_sub,cos_pi_div_two_sub,angle_cos,angle_sin] at pose
    exact pose

theorem Motion.to_finite_poses {S : Set Plane} (compact : IsCompact S) (connected : IsConnected S)
    {g : ℝ} {m : Motion} (moving : AdmitsMotion S g m)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) :
    ∃ (mid exit : Fin 8) (s : Set Plane) (z : ℝ), excludedPair (mid,exit) = false ∧
      FinitePoses S s mid exit z := by
  obtain ⟨mid,exit,s,z,he,_,hb⟩ := m.to_finite_poses_witness compact connected moving large
  exact ⟨mid,exit,s,z,he,hb⟩

end AmbidextrousSofa
