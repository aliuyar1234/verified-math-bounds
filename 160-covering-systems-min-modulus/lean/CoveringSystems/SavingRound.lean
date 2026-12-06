import CoveringSystems.SavingPrimeGain

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage

def downNat (x : Rat) := x.floor.toNat
def upNat (x : Rat) := x.ceil.toNat

theorem down_le (x : Rat) (non : 0≤x) : (downNat x:Rat)≤x := by
  have H : 0≤x.floor := Rat.le_floor_iff.mpr non
  have eq := Int.toNat_of_nonneg H
  have E := congrArg (fun z : Int => (z:Rat)) eq
  change (downNat x:Rat)=(x.floor:Rat) at E
  rw [E]; exact Rat.floor_le x

theorem le_up (x : Rat) : x≤(upNat x:Rat) := by
  have H : x.ceil≤((upNat x:Nat):Int) := by unfold upNat; omega
  exact Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr H)

theorem up_le {x : Rat} {n : Nat} (high : x≤(n:Rat)) : upNat x≤n := by
  have H : x.ceil≤(n:Int) := Rat.ceil_le_iff.mpr high
  unfold upNat; omega

def rounded (q : Nat) (δ l u : Rat) : Endpoints :=
  let v:=(q:Rat)⁻¹
  let full:=Fibre.cap δ*v*(Core.D:Rat)
  ⟨downNat (Fibre.goodDensity δ l*v*(Core.D:Rat)),upNat (Fibre.goodDensity δ u*v*(Core.D:Rat)),
    downNat full,upNat full,downNat ((Fibre.cap δ-Fibre.goodDensity δ u)*(Core.D:Rat)),downNat ((W:Rat)*Bellman.penalty δ u)⟩

private theorem pn (δ z : Rat) (below : δ<1) : 0≤Bellman.penalty δ z := by
  have hc:=Rat.le_of_lt (Fibre.cap_pos below)
  unfold Bellman.penalty Fibre.charge; split
  · have := Rat.mul_nonneg (show 0≤δ-z by grind only) hc; grind only
  · grind only

theorem rounded_valid (b : PrimeStage) (l u : Rat) :
    rateBands b.prime b.δ l u (rounded b.prime b.δ l u)=true := by
  apply decide_eq_true
  have hd:=Rat.natCast_nonneg (a:=Core.D)
  have hc:=Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
  have gu:=(Fibre.density_bounds (α:=u) b.δNonneg b.delta_lt).2.2
  obtain ⟨bad,g,_⟩:=Fibre.density_bounds (α:=l) b.δNonneg b.delta_lt
  have L:=Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_trans bad g) (Rat.le_of_lt b.u_pos)) hd
  have F:=Rat.mul_nonneg (Rat.mul_nonneg hc (Rat.le_of_lt b.u_pos)) hd
  have D:=Rat.mul_nonneg (show 0≤Fibre.cap b.δ-Fibre.goodDensity b.δ u by grind only) hd
  have P:=Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (pn b.δ u b.delta_lt)
  have hi:=Rat.mul_le_mul_of_nonneg_right b.cap_bound hd
  have G:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right gu (Rat.le_of_lt b.u_pos)) hd
  rw [Rat.one_mul] at hi
  exact ⟨down_le _ L,le_up _,up_le (Rat.le_trans G hi),down_le _ F,le_up _,up_le hi,down_le _ D,down_le _ P⟩

end CoveringSystems.SavingLedger.RoughStage
