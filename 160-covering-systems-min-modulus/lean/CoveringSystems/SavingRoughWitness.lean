import CoveringSystems.SavingRoughCounts
import CoveringSystems.CensusSuffixSchedule

namespace CoveringSystems.SavingLedger.RoughStage
open DivisorModel PrimeStage Census.Summary BandSieve HeightAtoms

def columnQuote (p h : Nat) (count : Nat → Nat) (r v : Nat) :=
  max 0 (lower p h (count (13224/p/r^v)) (count (13224/p^2/r^v)))

def accumulated (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | i+1 => accumulated f i+f (i+1)

def incrementQuote (b : PrimeStage) (h : Nat) (count : Nat → Nat) (r j : Nat) :=
  let C := columnQuote b.prime h count r
  Fibre.cap b.δ*min (C (j+1)) (max 0 (accumulated C j+C (j+1)-b.δ))

private theorem small_cut {p r v : Nat} (rough : 29≤p) : 13224/p/r^v<29^2 ∧ 13224/p^2/r^v<29^2 := by
  have p1 := Nat.div_le_div_left rough (by decide : 0<29) (a:=13224)
  have big := Nat.pow_le_pow_left rough 2
  have p2 := Nat.div_le_div_left big (by decide : 0<29^2) (a:=13224)
  have l := Nat.div_le_self (13224/p) (r^v); have u := Nat.div_le_self (13224/p^2) (r^v); omega

private theorem quote_bound (b : PrimeStage) (rough : 29≤b.prime) (depth : 60≤b.depth)
    (ds : List Nat) (pos : ∀ d∈ds,0<d) (cap : Nat → Nat) (counts : ∀ m,m<29^2 → upTo ds m≤cap m)
    (r v : Nat) (rp : 0<r) :
    columnQuote b.prime ds.length cap r v≤linearValue (fun d => localLoad 13225 d b) (ds.map (·*r^v)) := by
  let xs := ds.map (·*r^v)
  have pr : 0<r^v := Nat.pow_pos rp
  have positive : ∀ d∈xs,0<d := by
    intro d mem; obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem; exact Nat.mul_pos (pos z h) pr
  obtain ⟨c1,c2⟩ := small_cut (r:=r) (v:=v) rough
  have L (m : Nat) (small : m/r^v<29^2) : upTo xs m≤cap (m/r^v) := by
    rw [show upTo xs m=upTo ds (m/r^v) from shifted_count ds _ _ pr]; exact counts _ small
  have H := (bounds b rough depth xs positive (Nat.zero_le _) (Nat.zero_le _) (L _ c1) (L _ c2)).1
  have len : xs.length=ds.length := List.length_map _
  rw [len] at H
  have n : 0≤linearValue (fun d => localLoad 13225 d b) xs := weight_nonneg xs _ (fun d => load_nonneg ..)
  unfold columnQuote; grind

theorem increment_bound (b : PrimeStage) (rough : 29≤b.prime) (depth : 60≤b.depth)
    (ds : List Nat) (pos : ∀ d∈ds,0<d) (cap : Nat → Nat) (counts : ∀ m,m<29^2 → upTo ds m≤cap m)
    (r j : Nat) (rp : 0<r) : incrementQuote b ds.length cap r j≤chargeDelta 13225 r j b ds := by
  let C:=columnQuote b.prime ds.length cap r
  let f:=fun d => localLoad 13225 d b
  have col (i : Nat) := quote_bound b rough depth ds pos cap counts r i rp
  have sum (i : Nat) : accumulated C i≤linearValue f (extend r ds i) := by
    induction i with
    | zero => simpa [accumulated,f,extend,Nat.mul_one,C] using col 0
    | succ i ih =>
      have add := col (i+1)
      change accumulated C i+C (i+1)≤linearValue f (extend r ds i++_)
      rw [show linearValue f (extend r ds i++ds.map (·*r^(i+1)))=linearValue f (extend r ds i)+linearValue f (ds.map (·*r^(i+1))) by simp only [linearValue,List.map_append,List.sum_append]]
      change C (i+1)≤linearValue f (ds.map (·*r^(i+1))) at add
      grind only
  exact charge_delta_lower 13225 r j b ds _ _ (sum j) (col (j+1))

def envelope (count : Nat → Nat) (w m : Nat) := count m+w.log2*count (m/29)

/-- The height walk starts at one, even when the underlying smooth part has many divisors. -/
theorem integrate_path {base : List Nat} (pre : List PrimeStage) (rough : ∀ x∈pre,29≤x.prime)
    (f : Nat → Rat) (g : List Nat → Rat) (point : ∀ w hits ds,Path base w hits ds → f w≤g ds) :
    value pre f≤expectation pre g base := by
  have gen (bs : List PrimeStage) (good : ∀ x∈bs,29≤x.prime) (w : Nat) (hits ds : List Nat) (path : Path base w hits ds) :
      walk bs f w≤expectation bs g ds := by
    induction bs generalizing w hits ds with
    | nil => exact point w hits ds path
    | cons b bs ih =>
      rw [walk,act,expectation_step]; exact mass_mono (law_positive b) (fun e => ih
        (fun x mem => good x (by simp [mem])) _ _ _ (path.advance b.prime e (good b (by simp))))
  unfold value; rw [walk_eq]; exact gen pre rough 1 [] base .start

theorem expected_increment {base : List Nat} (pos : ∀ d∈base,0<d)
    (pre : List PrimeStage) (wide : ∀ b∈pre,29≤b.prime) (b : PrimeStage) (rough : 29≤b.prime)
    (depth : 60≤b.depth) (r j : Nat) (rp : 0<r) :
    value pre (fun w => incrementQuote b (base.length*w) (envelope (upTo base) w) r j)≤
      expectation pre (chargeDelta 13225 r j b) base := by
  apply integrate_path pre wide
  intro w hits ds h
  rw [← h.shape.1]
  exact increment_bound b rough depth ds (h.positive pos) _ (fun m small => h.upper pos m w.log2 small (Nat.lt_log2_self (n:=w))) r j rp

end CoveringSystems.SavingLedger.RoughStage
