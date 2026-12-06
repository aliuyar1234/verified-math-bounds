import CoveringSystems.SavingFrozenPrefix
import CoveringSystems.SavingFractions

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary HeightAtoms

def tailWord (hi low high h j : Nat) :=
  W*min (10000*h) ((j+2)*(10000*h)-high*hi)/(hi*(10000-low))

def tailPrice (hi low high h r k w : Nat) :=
  ((List.range k).map (fun i => tailWord hi low high (h*w) (min i 3)/r^(i+1))).sum

private theorem local_word {hi low high : Nat} (b : PrimeStage) (big : 13225≤b.prime) (top : b.prime≤hi)
    (loCap : (low:Rat)/10000≤b.δ) (hiCap : b.δ≤(high:Rat)/10000) (small : low≤5000)
    (depth : 1≤b.depth) (ds : List Nat) (pos : ∀ t∈ds,0<t) (r j : Nat) (rp : 0<r) :
    (tailWord hi low high ds.length j:Rat)≤(W:Rat)*chargeDelta 13225 r j b ds := by
  let h:=ds.length; let den:=hi*(10000-low)
  let a:=(low:Rat)/10000
  let u:=(high:Rat)/10000
  let z:=(h:Rat)*(hi:Rat)⁻¹
  let t:=min z (max 0 (((j+2:Nat):Rat)*z-u))
  have hiP : 0<hi := by omega
  have posD : 0<den := Nat.mul_pos hiP (by omega)
  have sw : (0:Rat)<(W:Rat) := by decide
  have highPos:=Rat.natCast_pos.mpr hiP
  have cpos:=Rat.le_of_lt (Fibre.cap_pos b.delta_lt)
  have capBelow : a<1 := by have := b.delta_lt; change a≤b.δ at loCap; grind
  have zpos : 0≤z := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr highPos))
  have tpos : 0≤t := by dsimp only [t]; grind
  have up : Fibre.cap a*t≤farHinge b.δ (hi:Rat)⁻¹ j h := by
    have L:=Rat.mul_le_mul_of_nonneg_right (Fibre.cap_mono loCap b.delta_lt) tpos
    have U:=Rat.mul_le_mul_of_nonneg_left (show t≤min z (max 0 (((j+2:Nat):Rat)*z-b.δ)) by dsimp only [t,u]; grind) cpos
    exact Rat.le_trans L U
  have exactB:=far_local_lower b big top depth r j rp ds pos
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans up exactB) (Rat.le_of_lt sw))
  let topN:=min (10000*h) ((j+2)*(10000*h)-high*hi)
  have unit : z*(hi:Rat)=(h:Rat) := by
    dsimp only [z]; rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt highPos),Rat.mul_one]
  have highEq : u*10000=(high:Rat) := Rat.div_mul_cancel (by decide)
  have lEq : a*10000=(low:Rat) := Rat.div_mul_cancel (by decide)
  have scale : (10000-low:Nat)+low=10000 := Nat.sub_add_cancel (by omega)
  have cast:=congrArg (fun x : Nat => (x:Rat)) scale
  rw [Rat.natCast_add] at cast
  have cEq : Fibre.cap a*((10000-low:Nat):Rat)=10000 := by
    have H:=Fibre.cap_cancel capBelow
    have D : ((10000-low:Nat):Rat)=(1-a)*10000 := by grind only
    rw [D,←Rat.mul_assoc,Rat.mul_comm (Fibre.cap a),H,Rat.one_mul]
  have zScale : z*(10000*(hi:Rat))=((10000*h:Nat):Rat) := by rw [Rat.natCast_mul]; grind only
  have tScale : (topN:Rat)≤t*(10000*(hi:Rat)) := by
    have mpos : 0≤10000*(hi:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    have lim1:=Rat.natCast_le_natCast.mpr (Nat.min_le_left (10000*h) ((j+2)*(10000*h)-high*hi))
    have lim2:=Rat.natCast_le_natCast.mpr (Nat.min_le_right (10000*h) ((j+2)*(10000*h)-high*hi))
    change (topN:Rat)≤_ at lim1 lim2
    have limit : (topN:Rat)≤max 0 (((j+2:Nat):Rat)*z-u)*(10000*(hi:Rat)) := by
      by_cases over : high*hi≤(j+2)*(10000*h)
      · have Q:=congrArg (fun x : Nat => (x:Rat)) (Nat.sub_add_cancel over)
        simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at Q
        have mono:=Rat.mul_le_mul_of_nonneg_right (show ((j+2:Nat):Rat)*z-u≤max 0 (((j+2:Nat):Rat)*z-u) by grind) mpos
        have id : (((j+2:Nat):Rat)*z-u)*(10000*(hi:Rat))=((j+2:Nat):Rat)*((10000*h:Nat):Rat)-(high:Rat)*(hi:Rat) := by
          have F (x y d : Rat) : (x-y)*d=x*d-y*d := by grind only
          rw [F,Rat.mul_assoc,zScale,←Rat.mul_assoc u,highEq]
        rw [id] at mono
        simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at mono
        grind only
      · have nil : topN=0 := by unfold topN; rw [Nat.sub_eq_zero_of_le (by omega)]; simp
        rw [nil]; exact Rat.mul_nonneg (show 0≤max 0 (((j+2:Nat):Rat)*z-u) by grind) mpos
    unfold t; by_cases order : z≤max 0 (((j+2:Nat):Rat)*z-u)
    · rw [show min z (max 0 (((j+2:Nat):Rat)*z-u))=z by grind,zScale]; exact lim1
    · rw [show min z (max 0 (((j+2:Nat):Rat)*z-u))=max 0 (((j+2:Nat):Rat)*z-u) by grind]; exact limit
  apply FixedLaw.floor_bound posD
  change ((W*topN:Nat):Rat)≤(W:Rat)*(Fibre.cap a*t)*((hi*(10000-low):Nat):Rat)
  have G:=Rat.mul_le_mul_of_nonneg_left tScale (Rat.le_of_lt sw)
  rw [Rat.natCast_mul,Rat.natCast_mul]
  have eq (w x c z b : Rat) : w*(c*z)*(x*b)=w*(z*((c*b)*x)) := by grind only
  rw [eq,cEq]; exact G

private theorem nat_sum_cast (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum:Nat):Rat)=(xs.map (fun x => (f x:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

private theorem inverse_power (p : Nat) (pos : 0<p) (j : Nat) : (p:Rat)⁻¹^j*((p^j:Nat):Rat)=1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Rat.pow_succ,Nat.pow_succ,Rat.natCast_mul]
    have I:=Rat.inv_mul_cancel (p:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
    calc
      _ = ((p:Rat)⁻¹^j*((p^j:Nat):Rat))*((p:Rat)⁻¹*(p:Rat)) := by grind only
      _ = _ := by rw [ih,I,Rat.one_mul]

private theorem weighted_local {hi low high r k : Nat} (b : PrimeStage) (big : 13225≤b.prime) (top : b.prime≤hi)
    (loCap : (low:Rat)/10000≤b.δ) (hiCap : b.δ≤(high:Rat)/10000) (small : low≤5000)
    (depth : 1≤b.depth) (ds : List Nat) (pos : ∀ t∈ds,0<t) (rp : 0<r) :
    (tailPrice hi low high ds.length r k 1:Rat)≤(W:Rat)*localLayered (stencil (r:Rat)⁻¹ k 3) r b ds := by
  unfold tailPrice localLayered layers
  rw [nat_sum_cast,stencil_sum,←FixedLaw.sum_scale]
  simp only [Nat.mul_one]
  apply FixedLaw.sum_bound; intro i _
  apply FixedLaw.floor_bound (Nat.pow_pos rp)
  have mult:=inverse_power r rp (i+1)
  have L:=local_word b big top loCap hiCap small depth ds pos r (min i 3) rp
  calc
    _≤(W:Rat)*chargeDelta 13225 r (min i 3) b ds := L
    _=((W:Rat)*chargeDelta 13225 r (min i 3) b ds)*((r:Rat)⁻¹^(i+1)*((r^(i+1):Nat):Rat)) := by rw [mult,Rat.mul_one]
    _=_ := by grind only

private theorem block_price {hi low high r k : Nat} (rp : 0<r) (small : low≤5000) (bs : List PrimeStage)
    (stages : ∀ b∈bs,13225≤b.prime ∧ b.prime≤hi ∧ (low:Rat)/10000≤b.δ ∧ b.δ≤(high:Rat)/10000 ∧ 1≤b.depth)
    (ds : List Nat) (pos : ∀ t∈ds,0<t) :
    (bs.length:Rat)*(tailPrice hi low high ds.length r k 1:Rat)≤(W:Rat)*Layered (stencil (r:Rat)⁻¹ k 3) r bs ds := by
  let m:=stencil (r:Rat)⁻¹ k 3
  induction bs with
  | nil =>
    simpa only [Smooth.Word,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul] using Smooth.word_zero rp k [] ds
  | cons b bs ih =>
    obtain ⟨big,top,l,u,dep⟩:=stages b (by simp)
    have B:=weighted_local (k:=k) b big top l u small dep ds pos rp
    have H:=ih (fun x hx => stages x (by simp [hx]))
    have grow {xs ys : List Nat} (sub : xs.Sublist ys) : Layered m r bs xs≤Layered m r bs ys :=
      mass_mono (Smooth.stencil_positive rp k) (fun j => delta_sublist 13225 r j bs sub)
    have E:=adds_divisors (Layered m r bs) grow [b] ds
    have C:=Rat.mul_le_mul_of_nonneg_left E (Rat.natCast_nonneg (a:=W))
    rw [show b::bs=[b]++bs from rfl,layered_append,single_layered,Rat.mul_add]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Rat.natCast_add,Rat.natCast_ofNat]
    dsimp only [m] at C
    grind only

/-- One frozen height distribution pays a uniform lower price at every stage in a block. -/
theorem tail_budget {r k pivot lo hi low high H earlier v : Nat} (base : List Nat) (pos : ∀ d∈base,0<d)
    (rp : 0<r) (start : 28≤pivot) (later : pivot≤lo) (order : lo≤hi) (small : low≤5000)
    (stages : ∀ b∈R4.between lo hi H,13225≤b.prime ∧ b.prime≤hi ∧ (low:Rat)/10000≤b.δ ∧ b.δ≤(high:Rat)/10000 ∧ 1≤b.depth)
    (g : Geometry) (wt : Nat → Nat) (law : Good g wt (R4.between 28 pivot H)) (positive : ∀ i,i<g.size → 0<g.height i)
    (unique : ((List.range g.size).map g.height).Nodup) (quote : v≤subtotal g wt (tailPrice hi low high base.length r k))
    (before : Budget r k 3 lo H earlier base) : Budget r k 3 hi H (earlier+(R4.between lo hi H).length*v) base := by
  let pre:=R4.between 28 pivot H; let block:=R4.between lo hi H
  let m:=stencil (r:Rat)⁻¹ k 3
  let f:=Layered m r block
  let price:=tailPrice hi low high base.length r k
  have wide (x : PrimeStage) (mem : x∈pre) : 29≤x.prime := by
    obtain ⟨p,h,he⟩:=List.mem_filterMap.mp mem; have low:=(List.mem_range'_1.mp h).1; rw [(R4.entry_info he).1]; omega
  have B:=integrate_path pre wide (base:=base) (fun w => (price w:Rat)*(block.length:Rat)) (fun ds => f ds*(W:Rat)) (by
    intro w hits ds path
    have Q:=block_price (k:=k) rp small block stages ds (path.positive pos)
    rw [path.shape.1] at Q
    dsimp only [price,tailPrice] at Q ⊢; simp only [Nat.mul_one] at Q
    simpa only [Rat.mul_comm (block.length:Rat),Rat.mul_comm (W:Rat)] using Q)
  rw [expectation_scale] at B
  have priceScale : value pre (fun w => (price w:Rat)*(block.length:Rat))=value pre (fun w => (price w:Rat))*(block.length:Rat) := by
    unfold value; exact expectation_scale ..
  rw [priceScale] at B
  have Q:=Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.natCast_le_natCast.mpr quote) (subtotal_bound pre g wt price law positive unique)) (Rat.natCast_nonneg (a:=block.length))
  have grow {xs ys : List Nat} (sub : xs.Sublist ys) : f xs≤f ys := mass_mono (Smooth.stencil_positive rp k) (fun j => delta_sublist 13225 r j block sub)
  have E:=expectation_ordered pre pos (g:=expectation (R4.between pivot lo H) f) (fun xs _ => adds_divisors f grow _ xs)
  rw [←expectation_concat] at E
  change expectation pre f base≤expectation (R4.between 28 pivot H++R4.between pivot lo H) f base at E
  rw [←StrikeGrid.between_append start later] at E
  have C:=Rat.mul_le_mul_of_nonneg_right E (Rat.natCast_nonneg (a:=W))
  unfold Budget at before ⊢
  rw [StrikeGrid.between_append (Nat.le_trans start later) order,layered_append,Rat.mul_add,Rat.natCast_add,Rat.natCast_mul]
  change _≤_+ (W:Rat)*expectation (R4.between 28 lo H) f base
  have F:=Rat.le_trans Q (Rat.le_trans B C)
  change (_:Rat)+ (block.length:Rat)*(v:Rat)≤_
  grind only

end CoveringSystems.SavingLedger.RoughStage
