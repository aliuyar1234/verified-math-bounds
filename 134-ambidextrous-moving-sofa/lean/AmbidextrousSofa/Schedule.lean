import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NormNum

namespace AmbidextrousSofa.Schedule
open Real

def halfTangents : List ℚ :=
  [1/20, 1/10, 4/29, 1/6, 3/16, 1/5, 3/14, 5/22, 6/25, 1/4, 5/19, 3/11,
   2/7, 3/10, 4/13, 8/25, 1/3, 17/50, 7/20, 4/11, 3/8, 5/13, 2/5, 7/17]

def pair (t : ℚ) : ℚ × ℚ := ((1-t^2)/(1+t^2), 2*t/(1+t^2))

def pairs : List (ℚ × ℚ) :=
  let half := halfTangents.map pair
  half ++ (half.reverse.map Prod.swap)

def co (i : Fin 48) := (pairs.getD i.val (0,0)).1
def si (i : Fin 48) := (pairs.getD i.val (0,0)).2

def cut (i : Fin 8) : Fin 48 := ([0,2,4,7,10,13,16,17] : List (Fin 48)).getD i.val 0

set_option maxRecDepth 8192 in
theorem table : ∀ i : Fin 48, 0 < co i ∧ co i < 1 ∧ 0 < si i ∧
    co i ^ 2 + si i ^ 2 = 1 ∧ co i.rev = si i := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cos_order : ∀ i j : Fin 48, i ≤ j → co j ≤ co i := by decide +kernel

theorem at_seventeen : co 17 = 2211/2789 ∧ si 17 = 1700/2789 := by decide +kernel

theorem last_cut : cut 7 = 17 := by decide +kernel

noncomputable def angle (i : Fin 48) := arccos (co i : ℝ)

theorem angle_range (i : Fin 48) : 0 < angle i ∧ angle i < π/2 := by
  obtain ⟨hp, hlt, _⟩ := table i
  exact ⟨arccos_pos.mpr (by exact_mod_cast hlt), arccos_lt_pi_div_two.mpr (by exact_mod_cast hp)⟩

theorem angle_cos (i : Fin 48) : cos (angle i) = (co i : ℝ) := by
  obtain ⟨hp, hlt, _⟩ := table i
  have hh : (0 : ℝ) < co i := by exact_mod_cast hp
  exact cos_arccos (by linarith) (by exact_mod_cast hlt.le)

theorem angle_sin (i : Fin 48) : sin (angle i) = (si i : ℝ) := by
  obtain ⟨_, _, hp, hsq, _⟩ := table i
  have h : (co i : ℝ)^2 + (si i : ℝ)^2 = 1 := by exact_mod_cast hsq
  rw [angle, sin_arccos, show 1 - (co i : ℝ)^2 = (si i : ℝ)^2 by linarith]
  exact Real.sqrt_sq (by exact_mod_cast hp.le)

theorem angle_mono : Monotone angle :=
  fun i j h => arccos_le_arccos (by exact_mod_cast cos_order i j h)

theorem angle_rev (i : Fin 48) : angle i.rev = π/2-angle i := by
  obtain ⟨h₀, hπ⟩ := angle_range i
  apply arccos_eq_of_eq_cos (by linarith) (by linarith [Real.pi_pos])
  rw [cos_pi_div_two_sub, angle_sin, (table i).2.2.2.2]

theorem angle17_le_quarter : angle 17 ≤ π/4 := by
  have h := angle_mono (show (17 : Fin 48) ≤ (17 : Fin 48).rev by decide)
  rw [angle_rev] at h
  linarith

end AmbidextrousSofa.Schedule
