import CoveringSystems.BandWitness
import CoveringSystems.CubicCut

namespace CoveringSystems.R4.SecantMoment
open DivisorModel PrimeStage BandSieve

private theorem bern (x : Rat) (pos : 0≤x) (n : Nat) : 1+(n:Rat)*x≤(1+x)^n := by
  induction n with
  | zero => simp; decide +kernel
  | succ n ih =>
    have C:=Rat.mul_le_mul_of_nonneg_right ih (show 0≤1+x by grind only)
    have T:=Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) pos) pos
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]; grind only

private theorem ordered_power {x y : Rat} (non : 0≤x) (le : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih non) (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans non le)))

private theorem pow_product (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ x,Rat.pow_succ y,ih]; grind only

private theorem charge_product (bs : List PrimeStage) (f : PrimeStage → Rat)
    (positive : ∀ b∈bs,0≤f b) (factors : ∀ b∈bs,momentFactor b≤1+64*f b) :
    let prod:=((bs.map (fun b => 1+f b)).prod)
    0≤prod ∧ 0≤(bs.map f).sum ∧ prod*(1-(bs.map f).sum)≤1 ∧ (bs.map momentFactor).prod≤prod^64 := by
  induction bs with
  | nil => change 0≤(1:Rat) ∧ 0≤(0:Rat) ∧ (1:Rat)*(1-0)≤1 ∧ (1:Rat)≤1^64; decide +kernel
  | cons b bs ih =>
    obtain ⟨prod,sum,small,old⟩:=ih (fun c h => positive c (by simp [h])) (fun c h => factors c (by simp [h]))
    let P:=(bs.map fun c => 1+f c).prod
    let T:=(bs.map f).sum
    have ge:=positive b (by simp); have factor:=factors b (by simp)
    have p : 0≤1+f b := by grind only
    have localBound : momentFactor b≤(1+f b)^64 := Rat.le_trans factor (bern (f b) ge 64)
    have M:=Rat.mul_le_mul_of_nonneg_left old (factor_nonneg b)
    have U:=Rat.mul_le_mul_of_nonneg_right localBound (Rat.pow_nonneg (n:=64) prod)
    have loss:=Rat.mul_nonneg (Rat.mul_nonneg prod ge) (show 0≤f b+T by dsimp only [T]; grind only)
    simp only [List.map_cons,List.sum_cons,List.prod_cons,pow_product]
    refine ⟨Rat.mul_nonneg p prod,by grind only,?_,Rat.le_trans M U⟩
    change (1+f b)*P*(1-(f b+T))≤1; change P*(1-T)≤1 at small; change 0≤P*f b*(f b+T) at loss; grind only

def coefficient (a : Nat) : Rat := (701/100)*Fibre.cap ((a:Rat)/10000)

def budget (l h a n s : Nat) : Rat :=
  (coefficient a/64)*(((n:Rat)*((l:Rat)+(h:Rat)-1)-(s:Rat))/(((l:Rat)-1)*((h:Rat)-1)))

private theorem growth (b : PrimeStage) {a : Nat} (big : 100003≤b.prime) (rate : b.δ=(a:Rat)/10000) :
    momentFactor b≤1+coefficient a*inverseGap b := by
  let v:=inverseGap b
  have p:=Rat.natCast_le_natCast.mpr big
  have pos:=Rat.le_of_lt (inverseGap_pos b)
  have cap:=Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
  have small : v≤1/10000 := by
    have L:=inv_order (x:=10000) (y:=(b.prime:Rat)-1) (by decide) (by grind only)
    exact Rat.le_trans L (by decide +kernel)
  have v2:=Rat.mul_le_mul_of_nonneg_right small pos
  have v3:=Rat.mul_le_mul_of_nonneg_right small (Rat.pow_nonneg (n:=2) pos)
  have T : 7*v+12*v^2+6*v^3≤(701/100)*v := by simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at v3 ⊢; grind only
  have M:=Rat.mul_le_mul_of_nonneg_left T cap
  have orig:=momentFactor_bound b
  change momentFactor b≤1+Fibre.cap b.δ*(7*v+12*v^2+6*v^3) at orig
  unfold coefficient; rw [←rate]; change _≤1+701/100*Fibre.cap b.δ*v; grind only

private theorem sum_values (bs : List PrimeStage) : (primeValues bs).sum=(((bs.map PrimeStage.prime).sum:Nat):Rat) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => change (b.prime:Rat)+(primeValues bs).sum=↑(b.prime+(bs.map PrimeStage.prime).sum); rw [Rat.natCast_add,ih]

private theorem prod_concat (l r : List Rat) : (l++r).prod=l.prod*r.prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.prod_cons,ih,Rat.mul_assoc]

theorem step {l h a n s U V : Nat} (H : Nat) (mem : (l,h,a,n,s)∈BandSieve.bands) (big : 100003<l) (ordered : l≤h) (cap : a≤5000)
    (small : 0<1-budget l h a n s)
    (number : (U:Rat)*((1-budget l h a n s)⁻¹)^64≤(V:Rat))
    (before : 1024*((finiteStages (l-1) H).map momentFactor).prod≤(U:Rat)) :
    1024*((finiteStages h H).map momentFactor).prod≤(V:Rat) := by
  let bs:=between (l-1) h H; let d:=coefficient a/64
  obtain ⟨len,psum,keys⟩:=scheduled_band mem H
  have B : (bs.map PrimeStage.prime).sum=s := psum
  have caps : (a:Rat)/10000<1 := by
    have one:=Rat.natCast_le_natCast.mpr cap; rw [Rat.div_def,show (10000:Rat)⁻¹=1/10000 by decide +kernel]; grind only
  have dn : 0≤d := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Fibre.cap_pos caps))) (by decide +kernel)
  have cb : 64*d=coefficient a := by dsimp only [d]; rw [Rat.mul_comm 64,Rat.div_mul_cancel (by decide)]
  let f:=fun b : PrimeStage => d*inverseGap b
  have data:=charge_product bs f (fun b _ => Rat.mul_nonneg dn (Rat.le_of_lt (inverseGap_pos b))) (fun b mem => by
    obtain ⟨lb,_,rate⟩:=keys b mem; have L:=growth b (by omega) rate
    dsimp only [f]; rw [←Rat.mul_assoc,cb]; exact L)
  obtain ⟨pos,_,sumBound,moment⟩:=data
  let P:=(bs.map fun b => 1+f b).prod
  let G:=((l:Rat)-1)*((h:Rat)-1)
  have left : (1:Rat)<(l:Rat) := Rat.natCast_lt_natCast.mpr (by omega : 1<l)
  have right : (1:Rat)<(h:Rat) := Rat.natCast_lt_natCast.mpr (by omega : 1<h)
  have gp : 0<G := Rat.mul_pos (by grind only) (by grind only)
  have recips:=reciprocal_secant_sum (primeValues bs) (l:=(l:Rat)) (h:=(h:Rat)) (c:=1) left (by
    intro p hp; obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hp; obtain ⟨lb,ub,_⟩:=keys b hb; exact ⟨Rat.natCast_le_natCast.mpr lb,Rat.natCast_le_natCast.mpr ub⟩)
  have E : ((primeValues bs).map (fun p => (p-1)⁻¹)).sum=(bs.map inverseGap).sum := by simp only [primeValues,List.map_map]; rfl
  rw [E,sum_values,B,show (primeValues bs).length=n from (List.length_map ..).trans len] at recips
  have cast : (bs.map f).sum=d*(bs.map inverseGap).sum := FixedLaw.sum_scale bs inverseGap d
  have payoff : (bs.map f).sum≤budget l h a n s := by
    rw [cast]; apply Rat.mul_le_mul_of_nonneg_left _ dn; apply Rat.le_of_mul_le_mul_right _ gp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt gp)]; exact recips
  have prod : P≤(1-budget l h a n s)⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ small; rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt small)]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (show 1-budget l h a n s≤1-(bs.map f).sum by grind only) pos) sumBound
  have T:=Rat.le_trans moment (ordered_power pos prod 64)
  have F:=Rat.mul_le_mul_of_nonneg_right before (product_nonneg bs)
  have Q:=Rat.mul_le_mul_of_nonneg_left T (Rat.natCast_nonneg (a:=U))
  rw [split_prefix (by omega : l-1≤h) H,List.map_append,prod_concat,←Rat.mul_assoc]
  exact Rat.le_trans F (Rat.le_trans Q number)

end CoveringSystems.R4.SecantMoment
