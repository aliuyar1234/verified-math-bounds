import CoveringSystems.SavingGridStep
import CoveringSystems.BandSchedule

namespace CoveringSystems.SavingLedger.FarBand
open DivisorModel PrimeStage Census.Summary

structure Data where
  low : Nat
  high : Nat
  num : Nat
  count : Nat
  atZero : Nat
  noHits : Nat
  jump : Nat → Nat
  common : Nat → Nat

def Data.cap (s : Data) := (s.num:Rat)/10000
def Data.stay (s : Data) := 1-Fibre.cap s.cap*(s.low:Rat)⁻¹
def Data.hit (s : Data) := (s.high:Rat)⁻¹*(1-(s.low:Rat)⁻¹)
def Data.den (s : Data) := s.low*s.high
def Data.first (s : Data) := s.low-1

def Data.test (s : Data) :=
  decide (13225≤s.low ∧ s.low≤s.high ∧ s.num≤5000 ∧ 0≤s.cap ∧ s.cap<1 ∧ 0≤s.stay ∧
    (s.atZero:Rat)≤(probScale:Rat)*s.stay ∧ s.noHits≤powerDown s.atZero s.count ∧
    0<s.den ∧ 0<s.den*(10000-s.num) ∧ (s.first:Rat)≤s.hit*s.den ∧
    ((s.first*10000:Nat):Rat)≤(Fibre.cap s.cap*s.hit)*((s.den*(10000-s.num):Nat):Rat)) &&
  rangeOK (fun j => decide (s.jump j≤retained s.count s.noHits (s.first*10000) (s.den*(10000-s.num)) j ∧
    s.common j≤retained s.count s.noHits s.first s.den j)) 0 6

structure Columns where
  jet : Nat → Nat → Nat
  gains : Nat → Nat

def Valid (g : Grid) (bs : List PrimeStage) (r : Columns) :=
  g.Gains bs r.gains ∧ ∀ j,j<3 → g.Jets bs j (r.jet j)

def zero : Columns := ⟨fun _ _ => 0,fun _ => 0⟩

theorem end_valid (g : Grid) : Valid g [] zero := by
  constructor
  · intro i ds _ _; change scaled 0≤0-0; decide +kernel
  · intro j _ i _ r _ ds _ _; change scaled 0≤0-0; decide +kernel

def Data.earn (s : Data) (jet upper : Nat) :=
  let load:=(upper:Rat)*((s.low:Rat)-1)⁻¹
  if load≤s.cap then min ((Fibre.cap s.cap-Fibre.cap load)*((s.high:Rat)⁻¹*scaled jet))
    ((s.cap-load)*Fibre.cap s.cap) else 0

def testJet (s : Data) (g : Grid) (old new : Columns) (i j : Nat) :=
  decide (scaled (new.jet j i)≤(s.count:Rat)*farHinge s.cap (s.high:Rat)⁻¹ j (g.low i)+scaled (old.jet j i)) ||
  decide (scaled (new.jet j i)≤(s.count:Rat)*farHinge s.cap (s.high:Rat)⁻¹ j (g.low i)+
    scaled (weighted 6 s.jump (fun k => g.jet (old.jet j) (g.low i*2^k))))

def testGain (s : Data) (g : Grid) (old new : Columns) (i : Nat) :=
  let upper:=g.low (i+1)-1
  decide (0<g.low i ∧ scaled (new.gains i)≤scaled (weighted 6 s.common (fun k => g.rangeMin old.gains (g.low i*2^k) (upper*2^k)))+
    (s.count:Rat)*scaled s.noHits*s.earn (old.jet 0 i) upper)

def testRow (s : Data) (g : Grid) (old new : Columns) (i : Nat) :=
  (decide (g.size≤i) || testGain s g old new i) && rangeOK (testJet s g old new i) 0 3

theorem block_valid {s : Data} (checked : s.test=true) {bs tail : List PrimeStage} (len : bs.length=s.count)
    (stages : ∀ b∈bs,s.low≤b.prime ∧ b.prime≤s.high ∧ b.δ=s.cap ∧ 1≤b.depth)
    (later : ∀ b∈tail,13225≤b.prime ∧ 1≤b.depth)
    {g : Grid} (sort : g.sorted) (found : g.located) {old new : Columns} (valid : Valid g tail old)
    (row : rangeOK (testRow s g old new) 0 (g.size+1)=true) : Valid g (bs++tail) new := by
  obtain ⟨param,words⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨lo,order,_,cn,small,stay,base,down,den,d2,w,v⟩:=of_decide_eq_true param
  let B : Block bs:=⟨s.low,s.high,s.cap,lo,order,cn,small,stages⟩
  have nZ:=(Rat.le_trans (Rat.natCast_le_natCast.mpr down) (powerDown_sound stay s.atZero base s.count))
  have Z:=scaled_bound nZ
  have cs : 0≤Fibre.cap s.cap*s.hit := Rat.mul_nonneg (Rat.le_of_lt (Fibre.cap_pos small)) B.hit_nonneg
  have jetW (k : Nat) (idx : k<6) : scaled (s.jump k)≤B.stay^bs.length*coefficient (bs.length:Rat) k*(Fibre.cap B.cap*B.hit)^k := by
    obtain ⟨j,_⟩:=of_decide_eq_true (each words k idx)
    simp only [show B.stay=s.stay from rfl,show B.cap=s.cap from rfl,show B.hit=s.hit from rfl,len]
    exact scaled_bound (Rat.le_trans (Rat.natCast_le_natCast.mpr j) (by simpa only [Rat.mul_assoc] using retained_sound cs stay d2 v nZ k))
  have cmnW (k : Nat) (idx : k<6) : scaled (s.common k)≤B.stay^bs.length*coefficient (bs.length:Rat) k*B.hit^k := by
    obtain ⟨_,j⟩:=of_decide_eq_true (each words k idx)
    simp only [show B.stay=s.stay from rfl,show B.hit=s.hit from rfl,len]
    exact scaled_bound (Rat.le_trans (Rat.natCast_le_natCast.mpr j) (by simpa only [Rat.mul_assoc] using retained_sound (show 0≤s.hit from B.hit_nonneg) stay den w nZ k))
  constructor
  · apply grid_gain_step B stay sort found valid.1 (valid.2 0 (by decide)) later 6 s.common cmnW
    intro i hi
    have pay := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (each row i (by omega))).1).resolve_left (by simp [Nat.not_le.mpr hi])
    obtain ⟨pos,amount⟩:=of_decide_eq_true pay
    refine ⟨pos,?_⟩
    rw [len]
    have earn:=B.earn_nonneg (fun _ => scaled (old.jet 0 i)) (fun _ => scaled_nonnegative _) (g.low i) (g.low (i+1)-1)
    have cmp:=Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left Z (Rat.natCast_nonneg (a:=s.count))) earn
    exact Rat.le_trans amount (Rat.add_le_add_left.mpr cmp)
  · intro j hj
    apply grid_jet_step B stay j (valid.2 j hj) later 6 s.jump jetW
    intro i hi
    have T:=each (Bool.and_eq_true_iff.mp (each row i (by omega))).2 j hj
    rcases Bool.or_eq_true_iff.mp T with small|amount
    · rw [len]; exact Or.inl (of_decide_eq_true small)
    · rw [len]; exact Or.inr (of_decide_eq_true amount)

theorem scheduled {s : Data} (test : s.test=true) {H total : Nat} (depth : 1≤H)
    (mem : (s.low,s.high,s.num,s.count,total)∈BandSieve.bands) (endPoint : s.high≤300000000)
    {g : Grid} (sort : g.sorted) (found : g.located) {old new : Columns}
    (valid : Valid g (R4.between s.high 300000000 H) old)
    (row : rangeOK (testRow s g old new) 0 (g.size+1)=true) :
    Valid g (R4.between (s.low-1) 300000000 H) new := by
  obtain ⟨len,_,bounds⟩:=BandSieve.scheduled_band mem H
  have prm := of_decide_eq_true (Bool.and_eq_true_iff.mp test).1
  have bd {l u : Nat} (b : PrimeStage) (hb : b∈R4.between l u H) : b.depth=H ∧ l<b.prime := by
    obtain ⟨q,hq,entry⟩:=List.mem_filterMap.mp hb
    have inside := (List.mem_range'_1.mp hq).1
    have eq:=(R4.entry_info entry).1
    unfold Schedule.entry at entry; split at entry <;> cases entry
    exact ⟨rfl,by omega⟩
  rw [StrikeGrid.between_append (by have := prm.2.1; omega : s.low-1≤s.high) endPoint]
  apply block_valid test len _ _ sort found valid row
  · intro b hb; obtain ⟨l,u,cap⟩:=bounds b hb; exact ⟨l,u,cap,(bd b hb).1 ▸ depth⟩
  · intro b hb; obtain ⟨eq,h⟩:=bd b hb; exact ⟨by have := prm.1; have := prm.2.1; omega,eq ▸ depth⟩

end CoveringSystems.SavingLedger.FarBand
