import CoveringSystems.SavingIncrement
import CoveringSystems.RoughDepth

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary

theorem count_eq (ds : List Nat) (m : Nat) (hm : 0<m) : Rough.count ds m=upTo ds (13224/m) := by
  unfold Rough.count upTo; congr 1; funext d; congr 1
  apply propext; rw [Nat.le_div_iff_mul_le hm]; unfold Rough.cutoff; omega

theorem shifted_count (ds : List Nat) (t m : Nat) (ht : 0<t) :
    upTo (ds.map (·*t)) m=upTo ds (m/t) := by
  simp only [upTo,List.countP_map,Function.comp_def,Nat.le_div_iff_mul_le ht]

def ideal (p h f s : Nat) : Rat :=
  ((h*p^2:Nat):Rat)/(Rough.den p:Rat)-(missing p f s:Rat)/(Rough.den p:Rat)

private theorem exact_ideal (b : PrimeStage) (ds : List Nat) :
    (Rough.load b.prime ds:Rat)/(Rough.den b.prime:Rat)=
      ideal b.prime ds.length (upTo ds (13224/b.prime)) (upTo ds (13224/b.prime^2)) := by
  have p := b.oneLt
  have Eq := Rough.load_add_excluded (ds:=ds) (Nat.le_of_lt p)
  unfold Rough.excluded at Eq
  rw [count_eq _ _ (by omega),count_eq _ _ (Nat.pow_pos (by omega))] at Eq
  have casted := congrArg (fun x : Nat => (x:Rat)) Eq
  change ((Rough.load b.prime ds + missing b.prime _ _:Nat):Rat)=_ at casted
  rw [Rat.natCast_add] at casted
  unfold ideal; simp only [Rat.div_def]; grind only

private theorem pow_decrease (b : PrimeStage) (i j : Nat) (le : i≤j) : b.u^j≤b.u^i := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n le ih =>
    rw [Rat.pow_succ]; have l := Rat.mul_le_mul_of_nonneg_left b.u_le_one (Rat.pow_nonneg (Rat.le_of_lt b.u_pos) (n:=n))
    grind only

def lower (p h f s : Nat) : Rat :=
  ideal p h f s-(h:Rat)*((p:Rat)⁻¹^60*((p:Rat)-1)⁻¹)

theorem bounds (b : PrimeStage) (rough : 29≤b.prime) (depth : 60≤b.depth) (ds : List Nat)
    (pos : ∀ d ∈ ds,0<d) {fl sl fh sh : Nat}
    (flb : fl≤upTo ds (13224/b.prime)) (slb : sl≤upTo ds (13224/b.prime^2))
    (fub : upTo ds (13224/b.prime)≤fh) (sub : upTo ds (13224/b.prime^2)≤sh) :
    lower b.prime ds.length fh sh≤linearValue (fun d => localLoad 13225 d b) ds ∧
    linearValue (fun d => localLoad 13225 d b) ds≤ideal b.prime ds.length fl sl := by
  let p:=b.prime
  let f:=upTo ds (13224/p)
  let s:=upTo ds (13224/p^2)
  have exactL := Geometric.load_exact b rough (by omega) ds pos
  rw [exact_ideal] at exactL
  have denPos : 0<(Rough.den p:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (by dsimp [p]; omega) (Nat.pow_pos (by dsimp [p]; omega)))
  have mono {f₁ f₂ s₁ s₂ : Nat} (F : f₁≤f₂) (S : s₁≤s₂) : ideal p ds.length f₂ s₂≤ideal p ds.length f₁ s₁ := by
    have rise := Nat.mul_le_mul_left (p-1) (Nat.add_le_add (Nat.mul_le_mul_left p F) S)
    have r := Rat.natCast_le_natCast.mpr rise
    have H := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt (Rat.inv_pos.mpr denPos))
    unfold ideal missing; simp only [Rat.div_def]; grind only
  have L := mono fub sub
  have U := mono flb slb
  have corr := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (pow_decrease b 60 (b.depth+1) (by omega)) (Rat.le_of_lt (inverseGap_pos b))) (Rat.natCast_nonneg (a:=ds.length))
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=ds.length)) (Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt b.u_pos) (n:=b.depth+1)) (Rat.le_of_lt (inverseGap_pos b)))
  change lower p ds.length fh sh≤_ ∧ _≤ideal p ds.length fl sl
  change _+_=ideal p ds.length f s at exactL
  change ideal p ds.length fh sh-(ds.length:Rat)*(b.u^60*inverseGap b)≤_ ∧ _≤_ 
  grind only

end CoveringSystems.SavingLedger.RoughStage
