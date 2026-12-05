import Polya.GlobalSupport
import Polya.Bernstein.D10.Model

noncomputable section
namespace Polya.Bernstein.D10
open Polya.GramReplay

private theorem global_shape :
    model.globalTests.all (fun a=>a.length==model.globalBasis.rows.length)=true := by decide +kernel

/-- Global numerical residual applied to actual positive moment matrices
with the certified modal support bounds. -/
theorem global_moment_bound (x : List ℝ) (y : ℕ → ℝ) (M V : ℝ)
    (box : MomentBox model.globalBasis y M V) (repr : Represents model.globalBasis x y)
    (psd : ∀ A ∈ model.globalTests, IsPositive A x) :
    model.globalBasis.scale*rawValue (globalStart model) x ≤
      (limits.globalCash:ℝ)*V+(limits.globalError:ℝ)*M := by
  have shape (A) (hA : A ∈ model.globalTests) : A.length=model.globalBasis.rows.length := by
    simpa using List.all_eq_true.mp global_shape A hA
  have h := global_support model globalFactors x y box repr shape psd
  rw [global_checked] at h
  exact h

end Polya.Bernstein.D10
