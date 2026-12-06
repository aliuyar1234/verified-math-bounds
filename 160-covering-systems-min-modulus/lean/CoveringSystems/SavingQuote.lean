import CoveringSystems.SavingWords

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary BandSieve

def col (p h r : Nat) (count : Nat → Nat) (v : Nat) :=
  word p h (count (13224/p/r^v)) (count (13224/p^2/r^v))

def colSum (c : Nat → Nat) : Nat → Nat
  | 0 => c 0
  | n+1 => colSum c n+c (n+1)

def inc (p a h r : Nat) (count : Nat → Nat) (j : Nat) :=
  let c:=col p h r count
  hingeWord a (colSum c j) (c (j+1))

def price (p a h r k limit : Nat) (count : Nat → Nat) :=
  ((List.range k).map (fun i => inc p a h r count (min i limit) / r^(i+1))).sum

private theorem inc_bound (b : PrimeStage) {a : Nat} (rough : 29≤b.prime) (cap : a≤5000)
    (rate : b.δ=(a:Rat)/10000) (h r : Nat) (count : Nat → Nat) (j : Nat) :
    (inc b.prime a h r count j:Rat)≤(W:Rat)*incrementQuote b h count r j := by
  let C := columnQuote b.prime h count r
  let c := col b.prime h r count
  have cells (v : Nat) : (c v:Rat)≤(W:Rat)*C v := word_bound rough
  have sums (v : Nat) : (colSum c v:Rat)≤(W:Rat)*accumulated C v := by
    induction v with
    | zero => exact cells 0
    | succ v ih =>
      rw [colSum,accumulated,Rat.natCast_add,Rat.mul_add]
      have add := cells (v+1); grind only
  exact hinge_bound b cap rate (sums j) (cells (j+1))

private theorem cancel_power (p : Nat) (pos : 0<p) (j : Nat) : (p:Rat)⁻¹^j*((p^j:Nat):Rat)=1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Rat.pow_succ,Nat.pow_succ,Rat.natCast_mul]
    have I := Rat.inv_mul_cancel (p:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
    calc
      _ = ((p:Rat)⁻¹^j*((p^j:Nat):Rat))*((p:Rat)⁻¹*(p:Rat)) := by grind only
      _ = _ := by rw [ih,I,Rat.one_mul]

private theorem quote_cast (xs : List Nat) (f : Nat → Nat) :
    (((xs.map f).sum:Nat):Rat)=(xs.map (fun i => (f i:Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]

def model (baseCount : Nat → Nat) (p a h r k limit w : Nat) :=
  price p a (h*w) r k limit (envelope baseCount w)

theorem model_sound {base w hits ds} (path : Path base w hits ds) (pos : ∀ d∈base,0<d)
    (b : PrimeStage) {a : Nat} (rough : 29≤b.prime) (cap : a≤5000) (rate : b.δ=(a:Rat)/10000)
    (depth : 60≤b.depth) (r k limit : Nat) (rp : 0<r) :
    (model (upTo base) b.prime a base.length r k limit w:Rat)≤
      (W:Rat)*localLayered (stencil (r:Rat)⁻¹ k limit) r b ds := by
  let n:=base.length*w
  let caps:=envelope (upTo base) w
  have counts (m : Nat) (small : m<29^2) := path.upper pos m w.log2 small (Nat.lt_log2_self (n:=w))
  have unitPos : 0≤(W:Rat) := Rat.natCast_nonneg
  have localLower (j : Nat) : (inc b.prime a n r caps j:Rat)≤(W:Rat)*chargeDelta 13225 r j b ds := by
    have H := increment_bound b rough depth ds (path.positive pos) caps counts r j rp
    rw [path.shape.1] at H
    exact Rat.le_trans (inc_bound b rough cap rate n r caps j) (Rat.mul_le_mul_of_nonneg_left H unitPos)
  unfold model price localLayered layers
  rw [quote_cast]
  rw [stencil_sum]
  rw [← FixedLaw.sum_scale]
  apply FixedLaw.sum_bound; intro i _
  apply FixedLaw.floor_bound (Nat.pow_pos rp)
  have eq := cancel_power r rp (i+1)
  have le := localLower (min i limit)
  calc
    _ ≤ (W:Rat)*chargeDelta 13225 r (min i limit) b ds := le
    _ = ((W:Rat)*chargeDelta 13225 r (min i limit) b ds)*((r:Rat)⁻¹^(i+1)*((r^(i+1):Nat):Rat)) := by rw [eq,Rat.mul_one]
    _ = _ := by grind only

end CoveringSystems.SavingLedger.RoughStage
