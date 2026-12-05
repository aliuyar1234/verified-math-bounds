import CrossingVariants.Paths
import CrossingVariants.Seeds

namespace CrossingVariants

private theorem cube_mono {a b : Q} (ha : 0 ≤ a) (ab : a ≤ b) : a^3 ≤ b^3 := by
  have hb : 0 ≤ b := by grind
  have l := Rat.mul_le_mul_of_nonneg_right ab ha
  have r := Rat.mul_le_mul_of_nonneg_left ab hb
  have h := Rat.mul_le_mul_of_nonneg_right (show a*a ≤ b*b by grind) ha
  have h' := Rat.mul_le_mul_of_nonneg_left ab (Rat.mul_nonneg hb hb)
  grind

def pathGain (d : Q) := 13/8*d^2-d
def quarticRate (d : Q) := 18/17689*(13/8-1/d)^3-5/(16*d^2)*(3+1/d)

/-- The path graph meets the GD density threshold, and the block count cancels
from its cubic lower bound. All three counts come from the degree profile. -/
theorem path_lower (ds : List Nat) (D : Nat) {n m d c : Q}
    (order : (ds.length : Q) = n) (degree : total ds (fun h => (h : Q)) = 2*m)
    (density : m = d*n) (centers : blocks ds D = c*n)
    (hn : 0 < n) (hd : 4 ≤ d) (hc : 0 ≤ c) (delta : 3*d ≤ D) :
    let N := (1+c)*n; let H := pathCount ds D
    (739/100 : Q)*N ≤ H ∧ n*(pathGain d)^3*N^2 ≤ H^3 := by
  let v := pathGain d
  let W := 1+2*c/3
  let N := (1+c)*n
  let H := pathCount ds D
  have h := split_path_cauchy ds D order degree density centers
  have de := Rat.mul_le_mul_of_nonneg_left (split_delta hc (by grind) delta) (Rat.le_of_lt hn)
  have dn := Rat.mul_nonneg (Rat.le_of_lt hn) (Rat.pow_nonneg (n := 2) (show 0≤d by grind))
  have poly := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (path_quadratic c)) dn
  have extra := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn) (show 0≤d by grind)) hc
  have low : n*v*W ≤ H := by unfold H v W pathGain; grind
  have diff := Rat.mul_nonneg (show 0 ≤ d-4 by grind) (show 0 ≤ 13/8*(d+4)-1 by grind)
  have big : 22 ≤ v := by unfold v pathGain; grind
  have Wn : 0 ≤ W := by unfold W; grind
  have nW := Rat.mul_nonneg (Rat.le_of_lt hn) Wn
  have linear := Rat.mul_le_mul_of_nonneg_right big nW
  have nc := Rat.mul_nonneg (Rat.le_of_lt hn) hc
  have cube := cube_mono (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn) (show 0≤v by grind)) Wn) low
  have part := Rat.mul_le_mul_of_nonneg_left (path_cube hc) (Rat.pow_nonneg (n := 3)
    (Rat.mul_nonneg (Rat.le_of_lt hn) (show 0≤v by grind)))
  change (739/100 : Q)*N ≤ H ∧ n*v^3*N^2 ≤ H^3
  constructor
  · dsimp only [W,N] at *; grind
  · change (n*v)^3*(1+c)^2 ≤ (n*v)^3*W^3 at part
    calc
      _ = (n*v)^3*(1+c)^2 := by dsimp [N]; grind
      _ ≤ (n*v)^3*W^3 := part
      _ = (n*v*W)^3 := by grind
      _ ≤ _ := cube

/-- External drawing construction and GD input for the path graph associated
to the *computed* block profile, with its exact vertex and edge counts. -/
structure PathDrawing (ds : List Nat) (D : Nat) (m x : Q) where
  crossings : Q
  disks : crossings ≤ 4*((D : Q)-1)^2*x+(5/4)*m*D*((D : Q)-1)^2
  gd : let N := (ds.length : Q)+blocks ds D; let H := pathCount ds D
    (739/100 : Q)*N ≤ H → (648/17689 : Q)*H^3/N^2 ≤ crossings

theorem divide_bundles {D m x y : Q} (hD : 1 < D)
    (drawing : y ≤ 4*(D-1)^2*x+(5/4)*m*D*(D-1)^2) :
    y/(4*(D-1)^2)-(5/16)*m*D ≤ x := by
  have pos := Rat.mul_pos (a := 4) (by decide +kernel) (Rat.pow_pos (n := 2) (show 0 < D-1 by grind))
  have cancel := Rat.div_mul_cancel (a := y) (Rat.ne_of_gt pos)
  apply Rat.le_of_mul_le_mul_right (c := 4*(D-1)^2) _ pos
  calc
    _ = y/(4*(D-1)^2)*(4*(D-1)^2)-(5/16)*m*D*(4*(D-1)^2) := by grind
    _ ≤ _ := by rw [cancel]; grind

theorem path_division {n m d x y D : Q} (hn : 0 < n) (hd : 4 ≤ d) (hx : 0 ≤ x)
    (density : m = d*n) (dl : 3*d ≤ D) (du : D ≤ 3*d+1)
    (lower : (648/17689 : Q)*n*(pathGain d)^3 ≤ y)
    (upper : y ≤ 4*(D-1)^2*x+(5/4)*m*D*(D-1)^2) :
    quarticRate d*d^4*n ≤ x := by
  have hd' : 0 < d := by grind
  have hm : 0 ≤ m := by rw [density]; exact Rat.mul_nonneg (Rat.le_of_lt hd') (Rat.le_of_lt hn)
  have hdD : 0 ≤ D := by grind
  have factor : 0 ≤ x+(5/16)*m*D := by have := Rat.mul_nonneg hm hdD; grind
  have dlta := Rat.mul_nonneg (show 0 ≤ 3*d-(D-1) by grind) (show 0 ≤ 3*d+(D-1) by grind)
  have comp := Rat.mul_le_mul_of_nonneg_right (show 4*(D-1)^2 ≤ 36*d^2 by grind) factor
  have up := Rat.mul_le_mul_of_nonneg_left du (Rat.mul_nonneg (a := 5/16) (by decide +kernel) hm)
  have d2 := Rat.pow_pos (n := 2) hd'
  have scale : 0 < 36*d^2 := by grind
  have upper' := Rat.mul_le_mul_of_nonneg_left up (Rat.le_of_lt scale)
  have divided := divide_bundles (show 1 < D by grind) upper
  have den := Rat.mul_pos (a := 4) (by decide +kernel) (Rat.pow_pos (n := 2) (show 0 < D-1 by grind))
  have intact : y ≤ (4*(D-1)^2)*(x+(5/16)*m*D) := by
    have mul := Rat.mul_le_mul_of_nonneg_right (show y/(4*(D-1)^2) ≤ x+(5/16)*m*D by grind only)
      (Rat.le_of_lt den)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den)] at mul; grind only
  have bound : (648/17689 : Q)*n*(pathGain d)^3 ≤ 36*d^2*(x+(5/16)*m*(3*d+1)) := by
    have H := Rat.le_trans lower (Rat.le_trans intact comp)
    grind
  have inv := Rat.div_mul_cancel (a := 1) (show d ≠ 0 by grind)
  have inv₂ := Rat.div_mul_cancel (a := 5) (show 16*d^2 ≠ 0 by grind)
  have gain : pathGain d = (13/8-1/d)*d^2 := by unfold pathGain; grind
  rw [gain] at bound
  apply Rat.le_of_mul_le_mul_right (c := 36*d^2) _ scale
  have eq : quarticRate d*d^4*n*(36*d^2) =
      (648/17689 : Q)*n*((13/8-1/d)*d^2)^3 - 36*d^2*((5/16)*m*(3*d+1)) := by
    unfold quarticRate; rw [density]; grind
  rw [eq]; grind

theorem quartic_from_paths (ds : List Nat) (D : Nat) {n m d x : Q}
    (order : (ds.length : Q) = n) (degree : total ds (fun h => (h : Q)) = 2*m)
    (density : m = d*n) (hn : 0 < n) (hd : 4 ≤ d) (hx : 0 ≤ x)
    (dl : 3*d ≤ D) (du : (D : Q) ≤ 3*d+1) (G : PathDrawing ds D m x) :
    quarticRate d*d^4*n ≤ x := by
  let c := blocks ds D/n
  have cb : c*n = blocks ds D := Rat.div_mul_cancel (by grind)
  have nn := total_nonneg ds (f := fun h => ((h/D : Nat) : Q)) (fun h _ => by exact_mod_cast Nat.zero_le _)
  have hc : 0 ≤ c := Rat.le_of_mul_le_mul_right (c := n) (by rw [cb]; change 0*n ≤ blocks ds D; grind [blocks]) hn
  obtain ⟨hit,cube⟩ := path_lower ds D order degree density cb.symm hn hd hc dl
  let N := (1+c)*n
  have eq : (ds.length : Q)+blocks ds D = N := by rw [order,← cb]; dsimp [N]; grind
  have gd := G.gd; rw [eq] at gd
  have low := gd hit
  have Np := Rat.mul_pos (show 0 < 1+c by grind) hn
  have N₂ : 0 < N^2 := Rat.pow_pos Np
  have cpos := Rat.mul_le_mul_of_nonneg_left cube (show (0 : Q) ≤ 648/17689 by decide +kernel)
  have lower := Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt N₂)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt N₂)] at lower
  apply path_division hn hd hx density dl du _ G.disks
  apply Rat.le_of_mul_le_mul_right (c := N^2) _ N₂
  change _ ≤ (pathCount ds D)^3 at cube
  change (648/17689 : Q)*(n*(pathGain d)^3*N^2) ≤ _ at cpos
  grind only
end CrossingVariants
