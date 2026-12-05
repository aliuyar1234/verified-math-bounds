import MartonPFR.SharedStage

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
noncomputable section

structure RowContext where
  ordinary : Array OrdinaryColumn
  shared : Array SharedColumn
  diagonal : KLCap
  general : KLCap
  points : Array KLCurvePoint

structure ProvenRow (v : RowContext) where
  raw : SparseRow
  positive {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ v.ordinary x) (sv : SharedValues w F τ v.shared x)
    (cl : ClusterValues w F τ v.shared x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (lic : DiagramLicenses τ v.diagonal.value v.general.value v.points) : 0 ≤ sparseValue raw x

def ProvenRow.zero (v : RowContext) : ProvenRow v where
  raw := []
  positive := by intros; simp [sparseValue]

def RowContext.ordinaryRow (v : RowContext) (s : OrdinarySource) (hs : s.check v.ordinary=true)
    (j : Fin v.points.size) (k : Nat) (r : SparseRow)
    (hp : 0<v.points[j].den ∧ 0<v.diagonal.den ∧ 0<v.general.den)
    (ok : sameRow r (scaledRow k (s.terms v.points[j] v.diagonal v.general))=true) : ProvenRow v where
  raw := r
  positive w F _ τ ha _ ov _ _ obj lic := by
    rw [sameRow_value ok,sparseValue_scale]
    exact mul_nonneg (by positivity) (s.sound hs (homogeneous w F) τ ha ov (by rwa [homogeneous_baseline])
      v.diagonal v.general hp.2.1 hp.2.2 lic j hp.1)

def RowContext.sharedRow (v : RowContext) (s : SharedSource) (hs : s.check v.ordinary v.shared=true)
    (j : Fin v.points.size) (k : Nat) (r : SparseRow) (hp : 0<v.points[j].den)
    (ok : sameRow r (scaledRow k (s.terms v.points[j]))=true) : ProvenRow v where
  raw := r
  positive w F sym τ ha _ ov sv cl obj lic := by
    rw [sameRow_value ok,sparseValue_scale]
    exact mul_nonneg (by positivity) (s.sound hs w F sym τ ha ov sv cl obj lic j hp)

def resolvedTerms {v : RowContext} (data : Array (ProvenRow v)) (i : Nat) : SparseRow :=
  (data[i]?.getD (.zero v)).raw

theorem MatrixReplay.withResolved {cols rows : Array SparseRow} {weights : Array Nat}
    (ht : isTranspose cols rows=true) (hs : rows.size=weights.size)
    (matrix : ∀ (x : Fin cols.size → ℝ), (∀ i, 0 < i → i < weights.size → 0 ≤ evaluate cols x i) → evaluate cols x 0≤0)
    (r : MatrixReplay) {v : RowContext} (data : Array (ProvenRow v)) (ok : r.sharedCheck rows cols.size (resolvedTerms data))
    {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ v.ordinary x) (sv : SharedValues w F τ v.shared x)
    (cl : ClusterValues w F τ v.shared x) (obj : x 0=minimumCost τ-2*meanCost τ w F)
    (h : DiagramLicenses τ v.diagonal.value v.general.value v.points) : sparseValue r.target x≤0 :=
  r.sharedSound ht hs matrix _ ok x (fun i _ => (data[i.val]?.getD (.zero v)).positive w F sym τ ha ov sv cl obj h)

end
end MartonPFR.Certificate
