import CoveringSystems.CensusRows
import CoveringSystems.BandRaw

namespace CoveringSystems.Census.Summary
open DivisorModel Rough HeightAtoms BandSieve

def lost (p a h f s : Nat) := min (δScale*missing p f s) (remaining p a h f s)

private theorem loss_decreasing (p a f s : Nat) {h k : Nat} (le : h≤k) : lost p a k f s≤lost p a h f s := by
  have H := Nat.sub_le_sub_right (Nat.mul_le_mul_right (p^2) le) (missing p f s)
  have L := Nat.sub_le_sub_left (Nat.mul_le_mul_left δScale H) (a*den p)
  unfold lost remaining; omega

private theorem upTo_zero {ds : List Nat} (pos : ∀ d∈ds,0<d) : upTo ds 0=0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h := pos d (by simp); have H := ih (fun q hq => pos q (by simp [hq]))
    change (d::ds).countP _=0
    rw [List.countP_cons]; change upTo ds 0+(if decide (d≤0) then 1 else 0)=0
    simp [Nat.not_le.mpr h,H]

private theorem fixed_count {d q : Nat} (lt : d<q) (ds : List Nat) (pos : ∀ t∈ds,0<t) (e : Nat) :
    upTo (extend q ds e) d=upTo ds d := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have pow : d<q^(e+1) := Nat.lt_of_lt_of_le lt (by simpa using Nat.pow_le_pow_right (by omega : 0<q) (by omega : 1≤e+1))
    rw [upTo_step ds _ _ _ (by omega),ih,Nat.div_eq_of_lt pow,upTo_zero pos,Nat.add_zero]

theorem frozen_loss {p : Nat} (hp : 1<p) (a : Nat) (bs : List PrimeStage)
    (fixed : ∀ b∈bs,13224/p<b.prime ∧ 13224/p^2<b.prime) (ds : List Nat) (pos : ∀ d∈ds,0<d) :
    expectation bs (fun xs => (loss p a xs:Rat)) ds=
      walk bs (fun h => (lost p a h (upTo ds (13224/p)) (upTo ds (13224/p^2)):Rat)) ds.length := by
  induction bs generalizing ds with
  | nil => rw [expectation,walk,loss_eq hp]; rfl
  | cons b bs ih =>
    rw [expectation_step,walk,act]
    apply mass_congr; intro e
    have H := fixed b (by simp)
    rw [ih (fun q hq => fixed q (by simp [hq])) _ (positive_extend (by have := b.oneLt; omega) pos _),
      fixed_count H.1 ds pos e,fixed_count H.2 ds pos e,length_extend]

private theorem walk_mul (bs : List PrimeStage) (f : Nat → Rat) (h t : Nat) :
    walk bs f (t*h)=walk bs (fun d => f (t*d)) h := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    rw [walk,act,walk,act]; apply mass_congr; intro e; rw [Nat.mul_assoc,ih]

theorem free_suffix {p a : Nat} (hp : 1<p) (bs : List PrimeStage)
    (fixed : ∀ b∈bs,13224/p<b.prime ∧ 13224/p^2<b.prime) (ds : List Nat) (pos : ∀ d∈ds,0<d) :
    expectation bs (fun xs => (loss p a xs:Rat)) ds=
      value bs (fun d => (lost p a (ds.length*d) (upTo ds (13224/p)) (upTo ds (13224/p^2)):Rat)) := by
  rw [frozen_loss hp a bs fixed ds pos]
  unfold value; rw [walk_eq bs (fun d => (lost p a (ds.length*d) (upTo ds (13224/p)) (upTo ds (13224/p^2)):Rat)) [1]]; simp only [List.length_cons,List.length_nil,Nat.zero_add]
  simpa only [Nat.mul_one] using walk_mul bs (fun h => (lost p a h (upTo ds (13224/p)) (upTo ds (13224/p^2)):Rat)) 1 ds.length

def rebate (p a t f s h : Nat) := lost p a t f s-lost p a (t*h) f s

private theorem rebate_balance (p a t f s h : Nat) (positive : 0<h) :
    rebate p a t f s h+lost p a (t*h) f s=lost p a t f s :=
  Nat.sub_add_cancel (loss_decreasing _ _ _ _ (by simpa using Nat.mul_le_mul_left t (show 1≤h by omega)))

private theorem height_positive (bs : List PrimeStage) (f g : Nat → Rat) (eq : ∀ h,0<h → f h=g h) :
    value bs f=value bs g := by
  unfold value; rw [walk_eq,walk_eq]
  have C (xs : List PrimeStage) (i : Nat) (hi : 0<i) : walk xs f i=walk xs g i := by
    induction xs generalizing i with
    | nil => exact eq _ hi
    | cons b xs ih => rw [walk,act,walk,act]; apply mass_congr; intro e; exact ih _ (Nat.mul_pos hi (by omega))
  exact C _ 1 (by decide)

def rebateSum (p a t f s : Nat) (g : Geometry) (w : Nat → Nat) :=
  ((List.range g.size).map (fun i => (w i/g.height i)*rebate p a t f s (g.height i))).sum

private theorem castSum (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum:Nat):Rat)=(xs.map (fun e => (f e:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

theorem rebate_bound (p a t f s : Nat) (g : Geometry) (bs : List PrimeStage) (w : Nat → Nat)
    (valid : Good g w bs) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup) :
    (rebateSum p a t f s g w:Rat)≤(FixedLaw.scale:Rat)*value bs (fun d => (rebate p a t f s d:Rat)) := by
  let gain (d : Nat) : Rat := (rebate p a t f s d:Rat)
  have atom (i : Nat) (hi : i∈List.range g.size) :
      (((w i/g.height i)*rebate p a t f s (g.height i):Nat):Rat)≤(FixedLaw.scale:Rat)*
        (probability bs (g.height i)*gain (g.height i)) := by
    have idx := List.mem_range.mp hi
    have H := valid i idx
    have L := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (w i) (g.height i))
    rw [Rat.natCast_mul] at L
    have le : ((w i/g.height i:Nat):Rat)≤(FixedLaw.scale:Rat)*probability bs (g.height i) := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (positive i idx)); grind only
    have score := Rat.mul_le_mul_of_nonneg_right le (Rat.natCast_nonneg (a:=rebate p a t f s (g.height i)))
    rw [Rat.natCast_mul]; dsimp only [gain]; grind only
  have M := FixedLaw.sum_bound atom
  rw [FixedLaw.sum_scale] at M
  have subset := subset_sum bs ((List.range g.size).map g.height) unique gain (fun _ => Rat.natCast_nonneg)
  simp only [List.map_map,Function.comp_def] at subset
  unfold rebateSum; rw [castSum]
  exact Rat.le_trans M (Rat.mul_le_mul_of_nonneg_left subset (Rat.natCast_nonneg (a:=FixedLaw.scale)))

def suffixCost (p a t f s : Nat) (g : Geometry) (w : Nat → Nat) :=
  StrikeGrid.ceilQuot (unit*(lost p a t f s*FixedLaw.scale-rebateSum p a t f s g w)) FixedLaw.scale

theorem suffix_cost_sound {p a : Nat} (hp : 1<p) (bs : List PrimeStage)
    (fixed : ∀ b∈bs,13224/p<b.prime ∧ 13224/p^2<b.prime) (ds : List Nat) (pos : ∀ x∈ds,0<x)
    (g : Geometry) (w : Nat → Nat) (valid : Good g w bs) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup) :
    expectation bs (fun xs => ((loss p a xs*unit:Nat):Rat)) ds≤
      (suffixCost p a ds.length (upTo ds (13224/p)) (upTo ds (13224/p^2)) g w:Rat) := by
  let t:=ds.length; let f:=upTo ds (13224/p); let s:=upTo ds (13224/p^2)
  let gain (d : Nat) := (rebate p a t f s d:Rat)
  let cost (d : Nat) := (lost p a (t*d) f s:Rat)
  let base := lost p a t f s
  let credit := rebateSum p a t f s g w
  have B := rebate_bound p a t f s g bs w valid positive unique
  change (credit:Rat)≤(FixedLaw.scale:Rat)*value bs gain at B
  have C := height_positive bs (fun h => gain h+cost h) (fun _ => (base:Rat)) (by
    intro h hh; exact (Rat.natCast_add ..).symm.trans (congrArg (fun z : Nat => (z:Rat)) (rebate_balance p a t f s h hh)))
  change expectation bs (fun xs => gain xs.length+cost xs.length) [1]=expectation bs (fun _ => (base:Rat)) [1] at C
  rw [expectation_add,expectation_constant] at C
  change value bs gain+value bs cost=(base:Rat) at C
  have raw : base*FixedLaw.scale≤(base*FixedLaw.scale-credit)+credit := by omega
  have raw' := Rat.natCast_le_natCast.mpr raw
  rw [Rat.natCast_mul,Rat.natCast_add] at raw'
  simp only [Rat.natCast_mul,expectation_scale,free_suffix hp _ fixed ds pos]
  apply StrikeGrid.roundUp (by decide : 0<FixedLaw.scale)
  change value bs cost*(unit:Rat)*(FixedLaw.scale:Rat)≤((unit*(base*FixedLaw.scale-credit):Nat):Rat)
  rw [Rat.natCast_mul]
  have lower : value bs cost*(FixedLaw.scale:Rat)≤((base*FixedLaw.scale-credit:Nat):Rat) := by grind only
  have M := Rat.mul_le_mul_of_nonneg_left lower (Rat.natCast_nonneg (a:=unit)); grind only

end CoveringSystems.Census.Summary
