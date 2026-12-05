import MartonPFR.SharedSource
import MartonPFR.SharedReplay

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

structure SharedCall where
  shared : Bool
  source : Nat
  point : Nat
  factor : Nat
  deriving Inhabited

structure SharedStage where
  replay : MatrixReplay
  points : Array KLCurvePoint
  diag : KLCap
  gen : KLCap
  uses : Array SharedCall

def SharedStage.term (q : SharedStage) (lib : Array OrdinarySource) (shared : Array SharedSource) (i : Nat) : SparseRow :=
  let u := q.uses[i]?.getD default
  let p := q.points[u.point]?.getD default
  scaledRow u.factor (if u.shared then (shared[u.source]?).elim [] (fun s => s.terms p)
    else (lib[u.source]?).elim [] (fun s => s.terms p q.diag q.gen))

def SharedStage.valid (q : SharedStage) (lib : Array OrdinarySource) (shared : Array SharedSource)
    (rows : Array SparseRow) (width : Nat) : Prop :=
  q.replay.sharedCheck rows width (q.term lib shared) ∧ 0 < q.diag.den ∧ 0 < q.gen.den ∧
  (∀ p : Fin q.points.size, 0 < q.points[p].den) ∧
  ∀ i : Fin rows.size, i.val ≠ 0 →
    let u := q.uses[i.val]?.getD default
    (if u.shared then u.source < shared.size else u.source < lib.size) ∧ u.point < q.points.size

instance SharedStage.validDecidable (q : SharedStage) (lib : Array OrdinarySource) (shared : Array SharedSource)
    (rows : Array SparseRow) (width : Nat) : Decidable (q.valid lib shared rows width) := by
  unfold SharedStage.valid
  infer_instance

theorem SharedStage.sound {cols rows : Array SparseRow} {weights : Array Nat}
    (ht : isTranspose cols rows = true) (hs : rows.size = weights.size)
    (matrix : ∀ (x : Fin cols.size → ℝ), (∀ i, 0 < i → i < weights.size → 0 ≤ evaluate cols x i) →
      evaluate cols x 0 ≤ 0)
    (q : SharedStage) (lib : Array OrdinarySource) (shared : Array SharedSource)
    (o : Array OrdinaryColumn) (t : Array SharedColumn) (ok : q.valid lib shared rows cols.size)
    (libOK : ∀ j : Fin lib.size, lib[j].check o = true)
    (shareOK : ∀ j : Fin shared.size, shared[j].check o t = true)
    {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ o x) (sv : SharedValues w F τ t x) (cl : ClusterValues w F τ t x)
    (obj : x 0 = minimumCost τ-2*meanCost τ w F)
    (lic : DiagramLicenses τ q.diag.value q.gen.value q.points) : sparseValue q.replay.target x ≤ 0 := by
  obtain ⟨ck,hd,hg,pts,good⟩ := ok
  apply q.replay.sharedSound ht hs matrix _ ck
  intro i hi
  let u := q.uses[i.val]?.getD default
  obtain ⟨h₁,h₂⟩ := good i hi
  change (if u.shared then u.source<shared.size else u.source<lib.size) at h₁
  let b : Fin q.points.size := ⟨u.point,h₂⟩
  rw [term,sparseValue_scale]
  apply mul_nonneg (by positivity)
  change 0 ≤ sparseValue (if u.shared then _ else _) x
  cases h : u.shared with
  | true =>
    have hb : u.source<shared.size := by simpa [h] using h₁
    let a : Fin shared.size := ⟨u.source,hb⟩
    have H := (shared[a]).sound (shareOK a) w F sym τ ha ov sv cl obj lic b (pts b)
    simpa only [a,b,Fin.getElem_fin,h,ite_true,u,Array.getElem?_eq_getElem hb,Array.getElem?_eq_getElem h₂,Option.elim_some,
      Option.getD_some] using H
  | false =>
    have hb : u.source<lib.size := by simpa [h] using h₁
    let a : Fin lib.size := ⟨u.source,hb⟩
    have H := (lib[a]).sound (libOK a) (homogeneous w F) τ ha ov
      (by rwa [homogeneous_baseline]) q.diag q.gen hd hg lic b (pts b)
    simpa only [a,b,Fin.getElem_fin,h,Bool.false_eq_true,ite_false,u,Array.getElem?_eq_getElem hb,Array.getElem?_eq_getElem h₂,
      Option.elim_some,Option.getD_some] using H

end MartonPFR.Certificate
