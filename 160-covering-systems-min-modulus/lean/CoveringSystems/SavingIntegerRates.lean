import CoveringSystems.SavingFractions
import CoveringSystems.SavingBroadStep

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary

def pool (p h f s : Nat) : Fraction := ⟨h*p^2-missing p f s,Rough.den p⟩

theorem pool_rep {p h f s : Nat} (prime : 1<p) (valid : missing p f s≤h*p^2) :
    (pool p h f s).Rep (ideal p h f s) := by
  have denpos : 0<Rough.den p := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have N:=congrArg (fun z : Nat => (z:Rat)) (Nat.sub_add_cancel valid)
  rw [Rat.natCast_add] at N
  refine ⟨denpos,?_⟩
  have A:=Rat.div_mul_cancel (a:=((h*p^2:Nat):Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr denpos))
  have B:=Rat.div_mul_cancel (a:=(missing p f s:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr denpos))
  change ((h*p^2-missing p f s:Nat):Rat)=ideal p h f s*(Rough.den p:Rat)
  unfold ideal; grind only

def scaledRates (p a : Nat) (l u : Fraction) : Endpoints :=
  let δ : Fraction:=⟨a,10000⟩
  let c:=δ.cap;let gL:=δ.good l;let gH:=δ.good u;let w : Fraction:=⟨Core.D,p⟩
  ⟨(gL.times w).floor,(gH.times w).ceil,(c.times w).floor,(c.times w).ceil,
    ((c.minus gH).times (.integer Core.D)).floor,(((δ.minus u).times c).times (.integer W)).floor⟩

theorem scaledRates_eq {p a : Nat} (prime : 1<p) (cap : a≤5000) {l u : Fraction} {L U : Rat}
    (ll : l.Rep L) (uu : u.Rep U) : scaledRates p a l u=rounded p ((a:Rat)/10000) L U := by
  let δ:=(a:Rat)/10000
  let A : Fraction:=⟨a,10000⟩
  let c:=Fibre.cap δ
  have dn : 0≤δ := (Fraction.division_rep a 10000 (by decide)).nonneg
  have less : δ<1 := by
    have C:=Rat.natCast_le_natCast.mpr cap
    dsimp only [δ]; rw [Rat.div_def,show (10000:Rat)⁻¹=1/10000 by decide +kernel]; grind only
  have D : A.Rep δ := Fraction.division_rep a 10000 (by decide)
  have C:=D.cap less
  have Gl:=D.good ll less;have Gh:=D.good uu less
  let weight : Fraction:=⟨Core.D,p⟩
  have F : weight.Rep ((p:Rat)⁻¹*(Core.D:Rat)) := by
    have X:=Fraction.division_rep Core.D p (by omega)
    rw [Rat.div_def,Rat.mul_comm] at X; exact X
  have lrep:=Gl.times F;have hrep:=Gh.times F;have crep:=C.times F
  have disc:=(C.minus Gh).times (Fraction.integer_rep Core.D)
  have discPos:=(Fibre.density_bounds (α:=U) dn less).2.2
  rw [show max 0 (Fibre.cap δ-Fibre.goodDensity δ U)=Fibre.cap δ-Fibre.goodDensity δ U by grind] at disc
  have pen:=((D.minus uu).times C).times (Fraction.integer_rep W)
  have ep : max 0 (δ-U)*Fibre.cap δ=Bellman.penalty δ U := by
    unfold Bellman.penalty Fibre.charge; split
    · rename_i h; rw [show max 0 (δ-U)=δ-U by grind]; grind only
    · rename_i h; rw [show max 0 (δ-U)=0 by grind]; grind only
  rw [ep,Rat.mul_comm] at pen
  unfold scaledRates rounded
  change Endpoints.mk (A.good l |>.times weight |>.floor) (A.good u |>.times weight |>.ceil)
    (A.cap.times weight |>.floor) (A.cap.times weight |>.ceil) ((A.cap.minus (A.good u)).times (.integer Core.D) |>.floor)
    (((A.minus u).times A.cap).times (.integer W) |>.floor)=_
  rw [lrep.floor_eq,hrep.ceil_eq,crep.floor_eq,crep.ceil_eq,disc.floor_eq,pen.floor_eq]
  simp only [Rat.mul_assoc,δ]

def broadRates (p a l u : Nat) : Endpoints := scaledRates p a
    ⟨word p l (13224/p) (13224/p^2),W⟩ (pool p u (Broad.least (13224/p)) (Broad.least (13224/p^2)))

theorem broadRates_eq {p a l u : Nat} (prime : 1<p) (cap : a≤5000)
    (ok : missing p (Broad.least (13224/p)) (Broad.least (13224/p^2))≤u*p^2) :
    broadRates p a l u=rounded p ((a:Rat)/10000) (Broad.lowLoad p l) (Broad.highLoad p u) :=
  scaledRates_eq prime cap (Fraction.division_rep _ W (by decide)) (pool_rep prime ok)

end CoveringSystems.SavingLedger.RoughStage
