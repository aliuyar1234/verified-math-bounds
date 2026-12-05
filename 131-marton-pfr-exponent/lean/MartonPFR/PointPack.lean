import MartonPFR.StageBootstrap

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
noncomputable section

def PointClaim (ps : Array KLCurvePoint) (diag gen ρ : ℝ) (p : KLCurvePoint) : Prop :=
  ∀ {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (τ : StdSimplex ℝ G → ℝ), Admissible τ → DiagramLicenses τ diag gen ps →
    ∀ (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G), (∀ c, translate (F c) c=F c) →
      minimumCost τ ≤ 2*meanCost τ w F + ρ*p.charge (cyclicX w F) (cyclicS w F)

private theorem extract {α : Type} {p : α → Prop} (out : Array α) (bank : Array {a : α // p a})
    (eqn : bank.map Subtype.val=out) (i : Fin out.size) : p out[i] := by
  subst out
  change p ((bank.map Subtype.val)[i.val])
  rw [Array.getElem_map]
  exact Subtype.property _

theorem packed_curves (ps : Array KLCurvePoint) (diag gen ρ : ℝ)
    (bank : Array {p : KLCurvePoint // PointClaim ps diag gen ρ p})
    (eqn : bank.map Subtype.val=ps) : SymmetricRows ps diag gen ρ := by
  intro T _ _ _ τ ha lic j w F sym
  exact extract ps bank eqn j τ ha lic w F sym

end
end MartonPFR.Certificate
