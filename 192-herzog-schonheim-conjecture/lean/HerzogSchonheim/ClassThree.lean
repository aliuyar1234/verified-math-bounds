module

public import HerzogSchonheim.ClassMatrix
public import HerzogSchonheim.ScalarTrace
import Mathlib.Tactic.Linarith

/-! # A noncentral involution in a finite simple group cannot have 3-power class size -/

public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsSimpleGroup G]
    {z : G} {s : Finset G} {b : ℕ}

private theorem piece (h : ClassOf s z) (hz : z*z = 1) (hn : ∃ x, x*z*x⁻¹ ≠ z)
    (hb : s.card = 3^b)
    {x : ℝ} (P : Matrix G G ℝ) (hr : (∑ g ∈ s, L g).charpoly.IsRoot x)
    (hP : P * P = P) (hpa : P * average G = 0)
    (hx : P * (∑ g ∈ s, L g) = x • P)
    (hl : ∀ g, P * L g = L g * P) (hu : ∀ g, P * R g = R g * P) :
    ∃ i : ℤ, (P * L z).trace = 3*i := by
  obtain ⟨T,hT⟩ := integral_sum s
  have ht := h.trace L P hl
  have he := h.trace R P hu
  rw [← h.same hz,hb,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [hb,Nat.cast_pow,Nat.cast_ofNat] at ht
  have heq : (P * R z).trace = (P * L z).trace :=
    mul_left_cancel₀ (by positivity : (3:ℝ)^b ≠ 0) (he.symm.trans ht)
  have hc : R z * ∑ g ∈ s, L g = (∑ g ∈ s, L g) * R z := by
    rw [h.same hz]
    exact (h.commute R _).symm
  have hh := scalar_or_triple T hT hr hP (by rw [← map_mul,hz,map_one])
    (by rw [← map_mul,hz,map_one]) hx (hl z) (hu z) (commute_LR z z).symm hc ht heq (by
      intro Q
      have hh := h.trace L Q (fun g => by
        unfold Q
        rw [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_assoc P (R z),← commute_LR,
          ← mul_assoc,hl g,mul_assoc])
      rw [hb,Nat.cast_pow,Nat.cast_ofNat] at hh
      exact hh)
  rcases hh with hh | hh
  · exact hh
  exact ⟨0,by rw [scalar_forces_zero hl hpa hz hn hh];simp⟩

theorem no_class_three (h : ClassOf s z) (hz : z*z = 1) (hn : ∃ x, x*z*x⁻¹ ≠ z)
    (hb : s.card = 3^b) : False := by
  let A := ∑ g ∈ s, L g
  let B := (1 : Matrix G G ℝ) - average G
  have hB : B * B = B := by
    unfold B
    rw [sub_mul,one_mul,mul_sub,mul_one,average_self,sub_self,sub_zero]
  have hle (g : G) : B * L g = L g * B := by
    unfold B
    rw [sub_mul,mul_sub,one_mul,mul_one,average_mul,mul_average]
  have hre (g : G) : B * R g = R g * B := by
    unfold B
    rw [sub_mul,mul_sub,one_mul,mul_one,average,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
    simp_rw [commute_LR]
  have hba : A * B = B * A := by
    unfold A
    rw [Finset.sum_mul,Finset.mul_sum]
    simp_rw [hle]
  obtain ⟨S,E,he,hs⟩ := spectral (h.symm hz)
  have hcell (x : ℝ) (hx : x ∈ S) : ∃ i : ℤ, (B * E x * L z).trace = 3*i := by
    obtain ⟨hr,hh,hx',hc⟩ := hs x hx
    have hu := hc B hba
    refine piece h hz hn hb (B * E x) hr ?_ ?_ ?_ ?_ ?_
    · rw [← mul_assoc,mul_assoc B (E x) B,hu,← mul_assoc,hB,mul_assoc,hh]
    · rw [← hu,mul_assoc,show B * average G = 0 by rw [show B = _ from rfl,sub_mul,one_mul,
        average_self,sub_self],mul_zero]
    · rw [mul_assoc,hx',mul_smul_comm]
    · intro g
      rw [mul_assoc,hc _ (h.commute L g),← mul_assoc,hle,mul_assoc]
    intro g
    have hv : A * R g = R g * A := by
      unfold A
      rw [h.same hz]
      exact h.commute R g
    rw [mul_assoc,hc _ hv,← mul_assoc,hre,mul_assoc]
  choose! i hi using hcell
  have hu : (B * L z).trace = 3*((∑ x ∈ S, i x : ℤ) : ℝ) := by
    conv_lhs => arg 1;lhs;rw [← mul_one B,← he,Finset.mul_sum]
    rw [Finset.sum_mul,Matrix.trace_sum,Int.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl hi
  have hne : z ≠ 1 := by rintro rfl;obtain ⟨x,hx⟩ := hn;simp at hx
  unfold B at hu
  rw [sub_mul,one_mul,average_mul,trace_sub,L_trace hne,average_trace] at hu
  have hh : (0:ℤ)-1 = 3*(∑ x ∈ S, i x) := by exact_mod_cast hu
  omega

end HerzogSchonheim.Involution
