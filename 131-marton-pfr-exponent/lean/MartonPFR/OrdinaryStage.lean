import MartonPFR.OrdinaryLibrary
import MartonPFR.MatrixReplay

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

structure OrdinaryStage where
  replay : MatrixReplay
  points : Array KLCurvePoint
  diag : KLCap
  gen : KLCap
  uses : Array (Nat × Nat)

def OrdinaryStage.term (q : OrdinaryStage) (lib : Array OrdinarySource) (i : Nat) : SparseRow :=
  let u := q.uses[i]?.getD (0,0)
  match lib[u.1]?, q.points[u.2]? with
  | some s, some p => s.terms p q.diag q.gen
  | _, _ => []

def OrdinaryStage.valid (q : OrdinaryStage) (lib : Array OrdinarySource) (rows : Array SparseRow) (width : Nat) : Prop :=
  q.replay.check rows width (q.term lib) ∧ 0 < q.diag.den ∧ 0 < q.gen.den ∧
  (∀ p : Fin q.points.size, 0 < q.points[p].den) ∧
  ∀ i : Fin rows.size, i.val ≠ 0 →
    let u := q.uses[i.val]?.getD (0,0)
    u.1 < lib.size ∧ u.2 < q.points.size

instance OrdinaryStage.validDecidable (q : OrdinaryStage) (lib : Array OrdinarySource)
    (rows : Array SparseRow) (width : Nat) : Decidable (q.valid lib rows width) := by
  unfold OrdinaryStage.valid
  infer_instance

theorem OrdinaryStage.sound {cols rows : Array SparseRow} {weights : Array Nat}
    (ht : isTranspose cols rows = true) (hs : rows.size = weights.size)
    (matrix : ∀ (x : Fin cols.size → ℝ), (∀ i, 0 < i → i < weights.size → 0 ≤ evaluate cols x i) →
      evaluate cols x 0 ≤ 0)
    (q : OrdinaryStage) (lib : Array OrdinarySource) (table : Array OrdinaryColumn)
    (hv : q.valid lib rows cols.size) (libOK : ∀ j : Fin lib.size, lib[j].check table = true)
    {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) (x : Nat → ℝ)
    (val : OrdinaryValues s τ table x) (obj : x 0 = minimumCost τ-2*s.baseline τ)
    (license : DiagramLicenses τ q.diag.value q.gen.value q.points) :
    sparseValue q.replay.target x ≤ 0 := by
  obtain ⟨check,hd,hg,points,valid⟩ := hv
  apply q.replay.sound ht hs matrix _ check
  intro i hi
  obtain ⟨h₁,h₂⟩ := valid i hi
  let u := q.uses[i.val]?.getD (0,0)
  let a : Fin lib.size := ⟨u.1,h₁⟩
  let b : Fin q.points.size := ⟨u.2,h₂⟩
  have H := (lib[a]).sound (libOK a) s τ ha val obj q.diag q.gen hd hg license b (points b)
  simpa only [term,a,b,u,Fin.getElem_fin,Array.getElem?_eq_getElem h₁,Array.getElem?_eq_getElem h₂] using H

end MartonPFR.Certificate
