import CoveringSystems.CensusRangeSum

namespace CoveringSystems.Census.Summary
open Rough HeightAtoms

private theorem affine_low (k u m T : Nat) (side : k*u≤T+k*m) :
    min (k*m) (T-k*(u-m))+k*u≤T+k*m := by
  have le := Nat.min_le_right (k*m) (T-k*(u-m))
  simp only [Nat.mul_sub] at le ⊢
  omega

private theorem affine_zero (k u m T : Nat) (side : T+k*m≤k*u) :
    min (k*m) (T-k*(u-m))=0 := by
  rw [Nat.mul_sub]; omega

def boundary (height : Nat → Nat) (C endPoint : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | fuel+1,l,h =>
    if l<h then let mid:=(l+h)/2
                if C*height mid≤endPoint then boundary height C endPoint fuel (mid+1) h
                else boundary height C endPoint fuel l mid
    else l

def upperSum (mass : PrefixMass) (E B C x y : Nat) :=
  E*mass.ordinary x+B*(mass.ordinary y-mass.ordinary x)-C*(mass.weighted y-mass.weighted x)

def fastCost (p a t f s : Nat) (g : Geometry) (mass : PrefixMass) (x y : Nat) :=
  let E:=δScale*missing p f s
  let B:=a*den p+E
  let C:=δScale*(t*p^2)
  let l:=lost p a t f s
  let rebate:=l*mass.ordinary g.size-upperSum mass E B C x y
  StrikeGrid.ceilQuot (unit*(l*FixedLaw.scale-rebate)) FixedLaw.scale

private theorem sum_balance (p a t f s : Nat) (g : Geometry) (w : Nat → Nat) (n : Nat) :
    lost p a t f s*cumul (fun i => w i/g.height i) n≤
      cumul (fun i => (w i/g.height i)*rebate p a t f s (g.height i)) n+
      cumul (fun i => (w i/g.height i)*lost p a (t*g.height i) f s) n := by
  induction n with
  | zero => simp [cumul]
  | succ n ih =>
    have b : lost p a t f s≤rebate p a t f s (g.height n)+lost p a (t*g.height n) f s := by unfold rebate; omega
    have H := Nat.mul_le_mul_left (w n/g.height n) b
    rw [Nat.mul_add] at H
    simp only [cumul,Nat.mul_add]; rw [Nat.mul_comm (lost p a t f s) (w n/g.height n)]; omega

theorem fast_cost_le {p a t f s x y : Nat} {g : Geometry} {wt : Nat → Nat} {mass : PrefixMass}
    (pre : mass.Valid g wt) (xy : x≤y) (yn : y≤g.size)
    (under : y=0 ∨ δScale*(t*p^2)*g.height (y-1)≤a*den p+δScale*missing p f s)
    (over : y=g.size ∨ a*den p+δScale*missing p f s≤δScale*(t*p^2)*g.height y) :
    suffixCost p a t f s g wt≤fastCost p a t f s g mass x y := by
  let A:=fun i => wt i/g.height i
  let L:=fun i => lost p a (t*g.height i) f s
  let E:=δScale*missing p f s
  let B:=a*den p+E
  let C:=δScale*(t*p^2)
  have align (i : Nat) : δScale*((t*g.height i)*p^2)=C*g.height i := by dsimp [C]; ac_rfl
  have mid (i : Nat) (_ : x≤i) (hi : i<y) : L i+C*g.height i≤B := by
    have H := Nat.mul_le_mul_left C (pre.order i (y-1) (by omega) (by omega))
    have lt := Nat.le_trans H (under.resolve_left (by omega))
    rw [← align i] at lt ⊢; exact affine_low _ _ _ _ lt
  have last (i : Nat) (l : y≤i) (h : i<g.size) : L i=0 := by
    have H := Nat.mul_le_mul_left C (pre.order y i l h)
    have lt := Nat.le_trans (over.resolve_left (by omega)) H
    rw [← align i] at lt; exact affine_zero _ _ _ _ lt
  have cut := clipped_sum (h:=g.height) (wt:=A) xy yn (fun i _ => Nat.min_le_left E (remaining p a (t*g.height i) f s)) mid last
  have u : cumul (fun i => A i*L i) g.size≤upperSum mass E B C x y := by
    unfold upperSum; rw [pre.ordinary x (by omega),pre.ordinary y yn,pre.weighted y yn,pre.weighted x (by omega)]; exact cut
  have eq := sum_balance p a t f s g wt g.size
  rw [←pre.ordinary _ (Nat.le_refl _),cumul_eq (fun i => (wt i/g.height i)*rebate p a t f s (g.height i))] at eq
  change lost p a t f s*mass.ordinary g.size≤rebateSum p a t f s g wt+cumul (fun i => A i*L i) g.size at eq
  have re : lost p a t f s*mass.ordinary g.size-upperSum mass E B C x y≤rebateSum p a t f s g wt := by omega
  have bound := Nat.mul_le_mul_left unit (Nat.sub_le_sub_left re (lost p a t f s*FixedLaw.scale))
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right bound _) 1

def fastTest (p a : Nat) (g : Geometry) (mass : PrefixMass) (r : Row) (i : Nat) :=
  let z:=r.point i
  let T:=a*den p
  let B:=T+δScale*missing p z.first z.second
  let C:=δScale*(z.height*p^2)
  let x:=boundary g.height C T 12 0 g.size
  let y:=boundary g.height C B 12 0 g.size
  decide (z.count 0=0 ∧ x≤y ∧ y≤g.size ∧ (y=0 ∨ C*g.height (y-1)≤B) ∧
    (y=g.size ∨ B≤C*g.height y) ∧ fastCost p a z.height z.first z.second g mass x y≤r.value i)

theorem row_fast_suffix {p a lo hi H m : Nat} (hp : 1<p) (j : 13224/p≤lo) (s : 13224/p^2≤lo)
    {g : Geometry} {w : Nat → Nat} (good : Good g w (R4.between lo hi H))
    (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup)
    {mass : PrefixMass} (cache : mass.Valid g w) (r : Row) (test : rangeOK (fastTest p a g mass r) 0 r.size=true) :
    Valid p a m (R4.between lo hi H) r := by
  apply row_suffix hp j s good positive unique
  unfold rangeOK; apply List.all_eq_true.mpr
  intro i h; have idx := (List.mem_range'_1.mp h).2
  obtain ⟨z,xy,yn,under,over,cost⟩ := of_decide_eq_true (each test i (by omega))
  exact decide_eq_true ⟨z,Nat.le_trans (fast_cost_le cache xy yn under over) cost⟩

end CoveringSystems.Census.Summary
