module

public import HerzogSchonheim.RegularActions
import Mathlib.Tactic.Linarith

/-! # The matrix of a conjugacy class of involutions -/

@[expose] public section
namespace HerzogSchonheim.Involution
open Matrix Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {z : G} {s : Finset G}

def ClassOf (s : Finset G) (z : G) : Prop :=
  ∀ y, y ∈ s ↔ ∃ x, x*z*x⁻¹ = y

omit [Fintype G] [DecidableEq G] in
theorem ClassOf.closed (h : ClassOf s z) (x : G) {y : G} (hy : y ∈ s) :
    x*y*x⁻¹ ∈ s := by
  obtain ⟨u,rfl⟩ := (h y).mp hy
  exact (h _).mpr ⟨x*u,by simp [mul_assoc]⟩

theorem ClassOf.commute (h : ClassOf s z) (M : G →* Matrix G G ℝ) (x : G) :
    (∑ g ∈ s, M g) * M x = M x * ∑ g ∈ s, M g := by
  rw [Finset.sum_mul,Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun y => x*y*x⁻¹) (fun y => x⁻¹*y*x)
  · exact fun _ hy => h.closed _ hy
  · intro y hy
    simpa using h.closed x⁻¹ hy
  · intro y _
    simp [mul_assoc]
  · intro y _
    simp [mul_assoc]
  intro y _
  rw [← map_mul,← map_mul]
  simp [mul_assoc]

theorem ClassOf.trace (h : ClassOf s z) (M : G →* Matrix G G ℝ) (P : Matrix G G ℝ)
    (hc : ∀ x, P * M x = M x * P) :
    (P * (∑ g ∈ s, M g)).trace = (s.card:ℝ) * (P * M z).trace := by
  rw [Finset.mul_sum,Matrix.trace_sum]
  have he (y : G) (hy : y ∈ s) : (P * M y).trace = (P * M z).trace := by
    obtain ⟨x,rfl⟩ := (h _).mp hy
    rw [map_mul,map_mul,← mul_assoc,← mul_assoc,hc x,mul_assoc (M x) P,
      Matrix.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

omit [Fintype G] [DecidableEq G] in
theorem ClassOf.inv (h : ClassOf s z) (hz : z*z = 1) {y : G} (hy : y ∈ s) : y⁻¹ ∈ s := by
  obtain ⟨x,rfl⟩ := (h y).mp hy
  exact (h _).mpr ⟨x,by rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,inv_eq_of_mul_eq_one_right hz];simp [mul_assoc]⟩

theorem entry (s : Finset G) (x y : G) :
    (∑ g ∈ s, L g) x y = if x*y⁻¹ ∈ s then 1 else 0 := by
  rw [Matrix.sum_apply]
  simp [L_apply,← div_eq_iff_eq_mul,div_eq_mul_inv]

omit [Fintype G] [DecidableEq G] in
theorem ClassOf.mem (h : ClassOf s z) (hz : z*z = 1) (x y : G) :
    x*y⁻¹ ∈ s ↔ y*x⁻¹ ∈ s :=
  ⟨fun hy => by simpa using h.inv hz hy,fun hy => by simpa using h.inv hz hy⟩

theorem ClassOf.same (h : ClassOf s z) (hz : z*z = 1) :
    ∑ g ∈ s, L g = ∑ g ∈ s, R g := by
  ext x y
  rw [entry,Matrix.sum_apply]
  have he : x*y⁻¹ ∈ s ↔ x⁻¹*y ∈ s := by
    rw [h.mem hz x y]
    constructor
    · intro hy
      simpa [mul_assoc] using h.closed x⁻¹ hy
    intro hy
    simpa [mul_assoc] using h.closed x hy
  simp only [R_apply,show ∀ u, x*u = y ↔ x⁻¹*y = u from fun _ =>
    ⟨fun e => inv_mul_eq_iff_eq_mul.mpr e.symm,fun e => (inv_mul_eq_iff_eq_mul.mp e).symm⟩,
    Finset.sum_ite_eq,he]

theorem ClassOf.symm (h : ClassOf s z) (hz : z*z = 1) :
    (∑ g ∈ s, L g).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply,entry,h.mem hz x y,star_trivial]

theorem integral_sum (s : Finset G) :
    ∃ T : Matrix G G ℤ, ∑ g ∈ s, L g = T.map (algebraMap ℤ ℝ) := by
  refine ⟨of fun x y => if x*y⁻¹ ∈ s then (1:ℤ) else 0,?_⟩
  ext x y
  simp [entry,Matrix.map_apply]

end HerzogSchonheim.Involution
