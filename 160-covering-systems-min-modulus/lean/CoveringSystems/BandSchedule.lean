import CoveringSystems.BandSieve.Bands
import CoveringSystems.MomentBand

namespace CoveringSystems.BandSieve
open PrimeCount

abbrev Band := Nat × Nat × Nat × Nat × Nat

def intervalCheck (x : Band) : Bool :=
  let (l,h,a,_,_) := x
  decide (100003<l ∧ l≤h ∧ h≤300000000) &&
    ((R4.caps l).val == a) &&
    R4.bands.all (fun r => decide (r.1≤l ∨ h<r.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem intervals : bands.all intervalCheck=true := by decide +kernel

private theorem fixedFold (rs : List (Nat × Nat)) {l p h : Nat} (lo : l≤p) (hi : p≤h)
    (fixed : ∀ r ∈ rs, r.1≤l ∨ h<r.1) (z : Nat) :
    rs.foldl (fun last r => if r.1≤p then r.2 else last) z =
    rs.foldl (fun last r => if r.1≤l then r.2 else last) z := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih =>
    have H := ih (fun q hq => fixed q (by simp [hq]))
    rcases fixed r (by simp) with a|a
    · simpa only [List.foldl_cons,ite_eq_left a,ite_eq_left (Nat.le_trans a lo)] using H r.2
    · simpa only [List.foldl_cons,ite_eq_right (by omega : ¬r.1≤p),ite_eq_right (by omega : ¬r.1≤l)] using H z

/-- Count, sum, and distortion for the actual scheduled prime stages. -/
theorem scheduled_band {l h a c s : Nat} (mem : (l,h,a,c,s) ∈ bands) (H : Nat) :
    let bs := R4.between (l-1) h H
    bs.length=c ∧ (bs.map PrimeStage.prime).sum=s ∧
      ∀ b ∈ bs, l≤b.prime ∧ b.prime≤h ∧ b.δ=(a : Rat)/10000 := by
  have hc := List.all_eq_true.mp intervals _ mem
  change (decide (100003<l ∧ l≤h ∧ h≤300000000) && ((R4.caps l).val==a) &&
    R4.bands.all (fun r => decide (r.1≤l ∨ h<r.1)))=true at hc
  obtain ⟨hl,all⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨imp,cap⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨large,le,top⟩ := of_decide_eq_true imp
  have fixed (r) (hr : r∈R4.bands) := of_decide_eq_true (List.all_eq_true.mp all r hr)
  have he := R4.split_prefix (lo:=l-1) (hi:=h) (by omega) H
  have count := congrArg List.length he
  rw [List.length_append,finiteStage_count,finiteStage_count] at count
  have sum := congrArg (fun bs : List PrimeStage => (bs.map PrimeStage.prime).sum) he
  change ((R4.finiteStages h H).map PrimeStage.prime).sum=_ at sum
  simp only [List.map_append,List.sum_append,finiteStage_sum] at sum
  obtain ⟨cval,sval⟩ := bands_correct _ mem
  change pi (l-1)+c=pi h at cval; change primeSum (l-1)+s=primeSum h at sval
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro b hb
  obtain ⟨p,hp,entry⟩ := List.mem_filterMap.mp hb
  obtain ⟨eq,_,hc⟩ := R4.entry_info entry
  obtain ⟨L,U⟩ := List.mem_range'_1.mp hp
  have low : l≤p := by omega
  have high : p≤h := by omega
  have capEq : R4.caps p=R4.caps l := by
    have ff := fixedFold R4.bands low high fixed 4644
    unfold R4.caps R4.numerator
    simp only [ite_eq_right (by omega : ¬p=2),ite_eq_right (by omega : ¬l=2),
      ite_eq_right (by omega : ¬p≤100003),ite_eq_right (by omega : ¬l≤100003),
      ite_eq_left (Nat.le_trans high top),ite_eq_left (Nat.le_trans le top),ff]
  rw [eq,hc,capEq,beq_iff_eq.mp cap]; exact ⟨low,high,rfl⟩

end CoveringSystems.BandSieve
