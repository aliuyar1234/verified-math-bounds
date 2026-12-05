import CrossingVariants.QuarticDensity
import CrossingVariants.PathGraph

namespace CrossingVariants

/-- The two topological inputs can be supplied separately. 'ordinary' is the
class of counts of the ordinary simple path graphs with their crossing numbers. -/
def PublishedGD (ordinary : DrawingClass) := ∀ {N H Y}, ordinary N H Y → 0 < N →
  (739/100 : Q)*N ≤ H → (648/17689 : Q)*H^3/N^2 ≤ Y

structure PathWitness (ordinary : DrawingClass) (ds : List Nat) (D : Nat) (m x : Q) where
  crossings : Q
  realizes : ordinary (ds.length+blocks ds D) (pathCount ds D) crossings
  construction : crossings ≤ 4*((D : Q)-1)^2*x+(5/4)*m*D*((D : Q)-1)^2

def DiskStripConstruction {S} (F : DrawingSemantics S) (ordinary : DrawingClass) :=
  ∀ {n m X} (mem : S n m X), 0 < n → 4*n ≤ m →
    PathWitness ordinary (degreeProfile (F.presentation mem)) (splitSize (m/n)) m X

def path_geometry {S ordinary} (F : DrawingSemantics S) (construction : DiskStripConstruction F ordinary)
    (gd : PublishedGD ordinary) : PathGeometry F := by
  intro n m X d hn hm
  let W := construction d hn hm
  let ds := degreeProfile (F.presentation d)
  let D := splitSize (m/n)
  have len : (ds.length : Q) = n := by simp only [ds,degreeProfile,List.length_map,List.length_finRange]; exact F.vertexCount d
  have B : 0 ≤ blocks ds D := total_nonneg ds (fun h _ => by exact_mod_cast Nat.zero_le _)
  exact ⟨W.crossings,W.construction,gd W.realizes (by change 0 < (ds.length : Q)+blocks ds D; rw [len]; grind)⟩

theorem geometric_headlines {S ordinary} (F : DrawingSemantics S) (C : DiskStripConstruction F ordinary)
    (gd : PublishedGD ordinary) :
    QuarticPair S 25 (1/395) (5/79) ∧ QuarticPair S 30 (1/328) (15/164) ∧
    QuarticPair S 40 (1/280) (1/7) ∧ QuarticPair S 50 (1/262) (25/131) ∧
    QuarticPair S 100 (3286747/784000000) (3286747/7840000) ∧
    CubeRootDensity S 80 (395/2) ∧ CubeRootDensity S 165 164 := by
  let h : PathGeometry F := path_geometry F C gd
  exact ⟨quartic_25 F h,quartic_30 F h,quartic_40 F h,quartic_50 F h,quartic_100 F h,
    quartic_density_80 F h,quartic_density_165 F h⟩

end CrossingVariants
