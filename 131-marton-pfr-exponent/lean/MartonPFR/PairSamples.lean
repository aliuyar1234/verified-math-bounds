import MartonPFR.OrdinaryStage
import MartonPFR.SharedObservations

open Convexity
open scoped Classical

namespace MartonPFR
open BinaryRows Certificate
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

def twoSources (P Q : StdSimplex ℝ G) : SourceFamily Unit G :=
  ⟨StdSimplex.single (),fun _ => P,fun _ => Q⟩

omit [AddCommGroup G] in
theorem two_baseline (P Q : StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    (twoSources P Q).baseline τ = (τ P+τ Q)/2 := by
  simp [SourceFamily.baseline,SourceFamily.worlds,SourceFamily.input,twoSources,average,independent,
    Fintype.sum_prod_type,fairBit,lawOfWeights_apply]
  ring

theorem binary_pair_entropy (U : Fin 2 → StdSimplex ℝ G) :
    entropyOf (independentInputs U) #[3] = entropy (convolve (U 0) (U 1)) := by
  let e := finTwoArrowEquiv G
  have he : (independentInputs U).map e = independent (U 0) (U 1) := by
    ext ⟨x,y⟩
    rw [reindex_map_equiv]
    change (∏ i : Fin 2, (U i).weights (e.symm (x,y) i)) = (U 0).weights x * (U 1).weights y
    rw [Fin.prod_univ_two]
    rfl
  have E : (scalar 3 : (Fin 2 → G) → G) = (fun p : G × G => p.1+p.2) ∘ e := by
    funext x
    change scalar 3 x = x 0+x 1
    rw [scalar,Fin.sum_univ_two]
    rfl
  rw [singleton_entropy,E,StdSimplex.map_comp,he,independent_sum_map]

theorem two_primary (P Q : StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    ((twoSources P Q).sample τ 2 2).center #[3] = ruzsaDistance P Q := by
  let s := twoSources P Q
  have B (i : Unit × Bool) : entropyOf ((s.sample τ 2 2).law i) #[3] = entropy (convolve P Q) := by
    rw [show (s.sample τ 2 2).law i = independentInputs (fun k : Fin 2 => s.input 2 i k) from rfl,binary_pair_entropy]
    rcases i with ⟨_,b⟩
    cases b <;> norm_num [s,SourceFamily.input,twoSources,Nat.testBit]
    rw [convolve_comm]
  change average s.worlds (fun i => entropyOf ((s.sample τ 2 2).law i) #[3]) - _ = _
  simp_rw [B]
  rw [average_const]
  change _ - (#[3].size:ℝ)*s.baseline entropy = _
  rw [two_baseline]
  norm_num [ruzsaDistance]

theorem same_primary (P : StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    ((twoSources P P).sample τ 2 0).center #[3] = ruzsaDistance P P := by
  let s := twoSources P P
  have B (i : Unit × Bool) : entropyOf ((s.sample τ 2 0).law i) #[3] = entropy (convolve P P) := by
    rw [show (s.sample τ 2 0).law i = independentInputs (fun k : Fin 2 => s.input 0 i k) from rfl,binary_pair_entropy]
    simp [s,SourceFamily.input,twoSources]
  change average s.worlds (fun i => entropyOf ((s.sample τ 2 0).law i) #[3]) - _ = _
  simp_rw [B]
  rw [average_const]
  change _ - (#[3].size:ℝ)*s.baseline entropy = _
  rw [two_baseline]
  norm_num [ruzsaDistance]

end
end MartonPFR
