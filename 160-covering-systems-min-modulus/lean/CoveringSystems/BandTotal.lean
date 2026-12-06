import CoveringSystems.BandTariff

namespace CoveringSystems.BandSieve
open StrikeGrid DivisorModel

def Tariff.total (q : Tariff) (n w k : Nat) : List Nat → Rat
  | [] => 0
  | u::us => q.line n w k u+q.total n w (k+1) us

def Tariff.amount (q : Tariff) (n w k m off tri rank : Rat) : Rat :=
  n*w*m*q.startLo + n*off*((q.startHi:Rat)-q.startLo) +
    (k*m+tri)*w*((q.endLo:Rat)-q.startLo) + (k*off+rank)*q.slope

theorem tariff_total (q : Tariff) (n w k : Nat) (xs : List Nat) :
    q.total n w k xs=q.amount n w k xs.length xs.sum (triangular xs.length) (rankTotal xs) := by
  induction xs generalizing k with
  | nil => simp [Tariff.total,Tariff.amount,rankTotal,triangular,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
  | cons u us ih =>
    rw [Tariff.total,ih]
    simp only [List.length_cons,List.sum_cons,rankTotal,triangular,Rat.natCast_add,Rat.natCast_ofNat]
    unfold Tariff.line Tariff.amount
    grind only

private theorem offset_total {lo : Nat} (bs : List PrimeStage) (low : ∀ b∈bs,lo≤b.prime) :
    (bs.map (fun b => b.prime-lo)).sum+bs.length*lo=(bs.map PrimeStage.prime).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have H := ih (fun c hc => low c (by simp [hc]))
    have h := low b (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

private theorem group_tariff (pre : List PrimeStage) (flat : PrimeStage)
    {lo hi a n : Nat} (large : 1<lo) (cap : a≤5000) (q : Tariff)
    (sl : raw pre lo a*(scale:Rat)≤q.startLo) (sh : raw pre hi a*(scale:Rat)≤q.startHi)
    (el : raw (pre++List.replicate n flat) lo a*(scale:Rat)≤q.endLo)
    (eh : raw (pre++List.replicate n flat) hi a*(scale:Rat)≤q.endHi)
    (taken bs : List PrimeStage) (len : taken.length+bs.length=n)
    (same : ∀ c∈taken++bs,c.depth=flat.depth ∧ c.δ=flat.δ ∧ flat.prime≤c.prime)
    (sched : ∀ c∈bs,29≤c.prime ∧ (R4.caps c.prime).val=a ∧ lo≤c.prime ∧ c.prime≤hi) :
    rawSum (pre++taken) bs*(scale:Rat)*((n*(hi-lo):Nat):Rat) ≤
      q.total n (hi-lo) taken.length (bs.map (fun b => b.prime-lo)) := by
  induction bs generalizing taken with
  | nil => simp [rawSum,Tariff.total,Rat.zero_mul]
  | cons b bs ih =>
    obtain ⟨minimum,delta,low,high⟩ := sched b (by simp)
    have one := stage_tariff pre taken flat (fun c hc => same c (List.mem_append_left _ hc)) large low high cap
      (by simp only [List.length_cons] at len; omega) q sl sh el eh
    have tail := ih (taken++[b]) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len)
      (by simpa [List.append_assoc] using same)
      (fun c hc => sched c (List.mem_cons_of_mem _ hc))
    simp only [rawSum,ite_eq_left minimum,delta,List.map_cons,Tariff.total]
    rw [List.append_assoc pre taken [b]]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at tail
    grind only

def rankLow (n off : Nat) := (n-1)*off/2
def rankHigh (n w off : Nat) := min ((n-1)*off) ((n*(n-1)/2)*w)

def tariffCheck (q : Tariff) (lo hi n s price : Nat) : Bool :=
  let off := s-n*lo
  let w := hi-lo
  let bill (j : Nat) := q.amount n w 0 n off (n*(n-1)/2 : Nat) j
  decide (bill (rankLow n off)≤(price:Rat)*((n*w:Nat):Rat) ∧
          bill (rankHigh n w off)≤(price:Rat)*((n*w:Nat):Rat))

theorem total_sound (pre : List PrimeStage) (flat : PrimeStage)
    {lo hi a n s price : Nat} (large : 1<lo) (width : lo<hi) (positive : 0<n) (cap : a≤5000)
    (q : Tariff) (sl : raw pre lo a*(scale:Rat)≤q.startLo) (sh : raw pre hi a*(scale:Rat)≤q.startHi)
    (el : raw (pre++List.replicate n flat) lo a*(scale:Rat)≤q.endLo)
    (eh : raw (pre++List.replicate n flat) hi a*(scale:Rat)≤q.endHi)
    (bs : List PrimeStage) (len : bs.length=n) (sum : (bs.map PrimeStage.prime).sum=s)
    (sorted : bs.Pairwise (fun b c => b.prime≤c.prime))
    (same : ∀ c∈bs,c.depth=flat.depth ∧ c.δ=flat.δ ∧ flat.prime≤c.prime)
    (sched : ∀ c∈bs,29≤c.prime ∧ (R4.caps c.prime).val=a ∧ lo≤c.prime ∧ c.prime≤hi)
    (ok : tariffCheck q lo hi n s price=true) : rawSum pre bs*(scale:Rat)≤(price:Rat) := by
  let xs := bs.map (fun b => b.prime-lo)
  have size : xs.length=n := (List.length_map ..).trans len
  have sm := offset_total bs (fun b hb => (sched b hb).2.2.1)
  have off : xs.sum=s-n*lo := by rw [sum,len] at sm; change xs.sum+n*lo=s at sm; omega
  have asc : xs.Pairwise (·≤·) := List.pairwise_map.mpr (sorted.imp (by intro b c h; exact Nat.sub_le_sub_right h _))
  have top (v : Nat) (hv : v∈xs) : v≤hi-lo := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv; exact Nat.sub_le_sub_right (sched b hb).2.2.2 _
  have ⟨low,high,tri,_⟩ := rank_limits xs (hi-lo) asc top
  rw [size,off] at low high
  rw [size,← triangle_halved] at tri
  have blo : rankLow n (s-n*lo)≤rankTotal xs := by unfold rankLow; omega
  have bhi : rankTotal xs≤rankHigh n (hi-lo) (s-n*lo) := Nat.le_min.mpr ⟨high,tri⟩
  have base := group_tariff pre flat large cap q sl sh el eh [] bs (by simpa using len) (by simpa using same) sched
  simp only [List.append_nil,List.length_nil] at base
  change _ ≤ q.total n (hi-lo) 0 xs at base
  rw [tariff_total,size,off,← triangle_halved] at base
  obtain ⟨L,R⟩ := of_decide_eq_true ok
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.mul_pos positive (Nat.sub_pos_of_lt width)))
  apply Rat.le_trans base
  by_cases slope : 0≤q.slope
  · apply Rat.le_trans _ R
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bhi) slope
    unfold Tariff.amount; grind only
  · apply Rat.le_trans _ L
    have slope' : 0≤ -q.slope := by grind only
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr blo) slope'
    unfold Tariff.amount; grind only

end CoveringSystems.BandSieve
