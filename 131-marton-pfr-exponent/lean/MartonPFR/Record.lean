import MartonPFR.R5Bootstrap
import MartonPFR.SymmetricStages
import MartonPFR.R5Results.Outer
import MartonPFR.R5Results.Genboot
import MartonPFR.R5Results.Gen
import MartonPFR.InnerStages

open Convexity
open scoped Classical Pointwise

namespace MartonPFR
noncomputable section
open Certificate Certificate.R5Common Certificate.R5KL

theorem r5_admissible_bounds : CommonFamily improvedTargets 1 1 :=
  closeCommon (fun _ _ _ _ τ h lic P => Outer.R5.bounded τ h lic P) (fun _ _ _ _ τ h lic P Q => Genboot.R5.bounded τ h lic P Q) commonSymmetric

theorem r5_general_bound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) (P Q : StdSimplex ℝ G) :
    minimumCost τ ≤ τ P+τ Q+Gen.R5.resultCap.value*ruzsaDistance P Q := by
  apply Gen.R5.bounded τ ha _ P Q
  exact r5_admissible_bounds.licenses (le_refl 1) τ (by simpa using ha)

theorem marton_kl_step9 {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] :
    KLSubgroupBound G Klstep9.R5.stage.result.value :=
  milestone_of_bootstraps (initialKL r5_admissible_bounds) (closeCurves r5_admissible_bounds specialSymmetric) G

theorem marton_kl_below_four {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] :
    KLSubgroupBound G klExponent :=
  kl_of_bootstraps (initialKL r5_admissible_bounds) (closeCurves r5_admissible_bounds specialSymmetric) G

theorem marton_covering_below_five (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent :=
  covering_below_five_of_kl n marton_kl_below_four A hA

theorem marton_covering_strict_exponent (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    coveringExponent < 5 ∧ ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ coveringExponent :=
  ⟨coveringExponent_lt_five,marton_covering_below_five n A hA⟩

end
end MartonPFR
