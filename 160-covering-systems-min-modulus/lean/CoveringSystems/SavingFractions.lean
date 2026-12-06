import CoveringSystems.SavingRound

namespace CoveringSystems.SavingLedger.RoughStage

structure Fraction where
  top : Nat
  bot : Nat

def Fraction.Rep (f : Fraction) (x : Rat) := 0<f.bot ∧ (f.top:Rat)=x*(f.bot:Rat)

namespace Fraction

def times (f g : Fraction) : Fraction := ⟨f.top*g.top,f.bot*g.bot⟩
def minus (f g : Fraction) : Fraction := ⟨f.top*g.bot-g.top*f.bot,f.bot*g.bot⟩
def cap (f : Fraction) : Fraction := ⟨f.bot,f.bot-f.top⟩
abbrev le (f g : Fraction) := f.top*g.bot≤g.top*f.bot
def good (δ x : Fraction) := if x.le δ then x.cap else δ.cap
def integer (n : Nat) : Fraction := ⟨n,1⟩
def floor (f : Fraction) := f.top/f.bot
def ceil (f : Fraction) := StrikeGrid.ceilQuot f.top f.bot

theorem integer_rep (n : Nat) : (integer n).Rep (n:Rat) := ⟨by exact Nat.zero_lt_one,by simp [integer,Rat.mul_one]⟩

theorem division_rep (n d : Nat) (hd : 0<d) : Rep ⟨n,d⟩ ((n:Rat)/(d:Rat)) :=
  ⟨hd,(Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))).symm⟩

theorem Rep.nonneg {f : Fraction} {x : Rat} (ok : f.Rep x) : 0≤x := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr ok.1)
  rw [Rat.zero_mul,←ok.2]; exact Rat.natCast_nonneg

theorem Rep.times {f g : Fraction} {x y : Rat} (l : f.Rep x) (r : g.Rep y) : (f.times g).Rep (x*y) := by
  refine ⟨Nat.mul_pos l.1 r.1,?_⟩
  simp only [Fraction.times,Rat.natCast_mul,l.2,r.2]; grind only

theorem Rep.le_iff {f g : Fraction} {x y : Rat} (l : f.Rep x) (r : g.Rep y) : f.le g ↔ x≤y := by
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr l.1) (Rat.natCast_pos.mpr r.1)
  constructor
  · intro test; have T:=Rat.natCast_le_natCast.mpr test
    change ((f.top*g.bot:Nat):Rat)≤((g.top*f.bot:Nat):Rat) at T
    simp only [Rat.natCast_mul,l.2,r.2] at T
    apply Rat.le_of_mul_le_mul_right _ pos; grind only
  · intro h; have T:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
    apply Rat.natCast_le_natCast.mp; change ((f.top*g.bot:Nat):Rat)≤((g.top*f.bot:Nat):Rat)
    simp only [Rat.natCast_mul,l.2,r.2]; grind only

theorem Rep.minus {f g : Fraction} {x y : Rat} (l : f.Rep x) (r : g.Rep y) : (f.minus g).Rep (max 0 (x-y)) := by
  refine ⟨Nat.mul_pos l.1 r.1,?_⟩
  by_cases order : y≤x
  · have cmp:= (r.le_iff l).mpr order
    change g.top*f.bot≤f.top*g.bot at cmp
    have B:=congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel cmp)
    simp only [Rat.natCast_add,Rat.natCast_mul] at B
    change ((f.top*g.bot-g.top*f.bot:Nat):Rat)=max 0 (x-y)*((f.bot*g.bot:Nat):Rat)
    rw [Rat.natCast_mul,show max 0 (x-y)=x-y by grind]; rw [l.2,r.2] at B; grind only
  · have cmp:=(l.le_iff r).mpr (show x≤y by grind)
    change f.top*g.bot≤g.top*f.bot at cmp
    change ((f.top*g.bot-g.top*f.bot:Nat):Rat)=_
    rw [Nat.sub_eq_zero_of_le cmp,show max 0 (x-y)=0 by grind,Rat.zero_mul]; rfl

theorem Rep.cap {f : Fraction} {x : Rat} (l : f.Rep x) (small : x<1) : f.cap.Rep (Fibre.cap x) := by
  have P:=Rat.natCast_pos.mpr l.1
  have T:=Rat.mul_lt_mul_of_pos_right small P
  rw [Rat.one_mul,←l.2] at T
  have lt:=Rat.natCast_lt_natCast.mp T
  have diff:=congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt lt))
  simp only [Rat.natCast_add] at diff
  have eq : ((f.bot-f.top:Nat):Rat)=(1-x)*(f.bot:Rat) := by have H:=l.2; grind only
  refine ⟨by change 0<f.bot-f.top; omega,?_⟩
  change (f.bot:Rat)=Fibre.cap x*((f.bot-f.top:Nat):Rat)
  rw [eq,←Rat.mul_assoc,Rat.mul_comm (Fibre.cap x),Fibre.cap_cancel small,Rat.one_mul]

theorem Rep.good {δ f : Fraction} {d x : Rat} (pd : δ.Rep d) (px : f.Rep x) (small : d<1) : (δ.good f).Rep (Fibre.goodDensity d x) := by
  unfold Fraction.good Fibre.goodDensity; by_cases order : x≤d
  · rw [ite_eq_left ((px.le_iff pd).mpr order),ite_eq_left order]; exact px.cap (by grind only)
  · rw [ite_eq_right (fun le => order ((px.le_iff pd).mp le)),ite_eq_right order]; exact pd.cap small

theorem Rep.floor_eq {f : Fraction} {x : Rat} (rep : f.Rep x) : f.floor=downNat x := by
  have pos:=Rat.natCast_pos.mpr rep.1
  have bound : (f.floor:Rat)≤x := FixedLaw.floor_bound rep.1 (by rw [rep.2]; exact Rat.le_refl)
  have floorInt := (Rat.le_floor_iff (x:=(f.floor:Int))).mpr bound
  have F:=Rat.mul_le_mul_of_nonneg_right (down_le x rep.nonneg) (Rat.le_of_lt pos)
  rw [←rep.2,←Rat.natCast_mul] at F
  have cmp:= (Nat.le_div_iff_mul_le rep.1).mpr (Rat.natCast_le_natCast.mp F)
  change downNat x≤f.floor at cmp
  unfold downNat at *; omega

private theorem roundUp_data (n d : Nat) (pos : 0<d) : n≤StrikeGrid.ceilQuot n d*d := by
  have E:=Nat.div_add_mod (n+d-1) d
  have M:=Nat.mod_lt (n+d-1) pos
  unfold StrikeGrid.ceilQuot; rw [Nat.mul_comm]; omega

theorem Rep.ceil_eq {f : Fraction} {x : Rat} (rep : f.Rep x) : f.ceil=upNat x := by
  have H:=Rat.natCast_le_natCast.mpr (roundUp_data f.top f.bot rep.1)
  rw [Rat.natCast_mul,rep.2] at H
  have ceilHi : upNat x≤f.ceil := up_le (Rat.le_of_mul_le_mul_right H (Rat.natCast_pos.mpr rep.1))
  have F:=Rat.mul_le_mul_of_nonneg_right (le_up x) (Rat.le_of_lt (Rat.natCast_pos.mpr rep.1))
  rw [←rep.2,←Rat.natCast_mul] at F
  have cmp:=Rat.natCast_le_natCast.mp F
  have hd:=rep.1
  have step : (f.top+f.bot-1)/f.bot≤upNat x := by
    apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul hd).mpr; rw [Nat.succ_mul]; omega
  exact Nat.le_antisymm step ceilHi

end Fraction
end CoveringSystems.SavingLedger.RoughStage
