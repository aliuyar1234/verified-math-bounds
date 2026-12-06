import CoveringSystems.CensusSuffix
import CoveringSystems.CensusSum

namespace CoveringSystems.Census.Summary
open DivisorModel Rough HeightAtoms

private theorem fixedStages {lo hi H p : Nat} (j : 13224/p≤lo) (s : 13224/p^2≤lo) :
    ∀ b∈R4.between lo hi H,13224/p<b.prime ∧ 13224/p^2<b.prime := by
  intro b mem
  obtain ⟨q,hq,he⟩ := List.mem_filterMap.mp mem
  have a := (List.mem_range'_1.mp hq).1
  rw [(R4.entry_info he).1]; omega

private theorem pos_of_zero {ds : List Nat} (h : upTo ds 0=0) : ∀ d∈ds,0<d := by
  intro d hd
  have H := List.countP_eq_zero.mp h d hd
  exact Nat.lt_of_not_ge (by simpa using H)

def suffixCheck (p a : Nat) (g : Geometry) (w : Nat → Nat) (r : Row) (i : Nat) :=
  let x := r.point i
  decide (x.count 0=0 ∧ suffixCost p a x.height x.first x.second g w≤r.value i)

theorem row_suffix {p a lo hi H m : Nat} (hp : 1<p) (j : 13224/p≤lo) (s : 13224/p^2≤lo)
    {g : Geometry} {w : Nat → Nat} (good : Good g w (R4.between lo hi H))
    (positive : ∀ i,i<g.size → 0<g.height i) (unique : ((List.range g.size).map g.height).Nodup)
    (r : Row) (test : rangeOK (suffixCheck p a g w r) 0 r.size=true) :
    Valid p a m (R4.between lo hi H) r := by
  intro i idx ds h
  obtain ⟨zero,price⟩ := of_decide_eq_true (each test i idx)
  have pos := pos_of_zero ((h.small 0 (Nat.zero_le _)).symm.trans zero)
  have L := suffix_cost_sound (a:=a) hp _ (fixedStages j s) ds pos g w good positive unique
  rw [← h.height,← h.first,← h.second] at L
  exact Rat.le_trans L (Rat.natCast_le_natCast.mpr price)

theorem start_good (g : Geometry) (cell : Nat → Nat) (check : (List.range g.size).all (fun i =>
    decide (cell i≤(if g.height i=1 then FixedLaw.scale else 0)))=true) : Good g cell [] := by
  intro i hi
  have bound := Rat.natCast_le_natCast.mpr (of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi)))
  by_cases eq : g.height i=1
  · rw [ite_eq_left eq] at bound
    simpa [probability,DivisorModel.expectation,flag,eq,Rat.mul_one] using bound
  · rw [ite_eq_right eq] at bound
    simpa [probability,DivisorModel.expectation,flag,eq,Ne.symm eq,Rat.mul_zero] using bound

theorem block_origin {n H : Nat} : R4.between n n H=[] := by simp [R4.between]

theorem law_step {lo left right q a H : Nat} (le : lo≤left) (order : left≤right)
    (bound : right≤100003) (depth : 60≤H)
    (keys : HeightAtoms.Middle.keys left right=[(q,a)])
    {g : Geometry} (links : Linked g) {prev next : Nat → Nat}
    (valid : Good g prev (R4.between lo left H)) (proof : Checked g prev next q a) :
    Good g next (R4.between lo right H) := by
  have align := (Middle.actual_keys (lo:=left) bound H).trans keys
  have ds (b : PrimeStage) (hb : b∈R4.between left right H) :
      60≤b.depth ∧ b.δ=(((R4.caps b.prime).val:Nat):Rat)/10000 := by
    obtain ⟨p,_,he⟩ := List.mem_filterMap.mp hb
    obtain ⟨pEq,_,cap⟩ := R4.entry_info he
    have d : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    rw [d,pEq]; exact ⟨depth,cap⟩
  have trace : Trace g prev [(q,a)] next := .cons proof (.nil _)
  rw [StrikeGrid.between_append le order H]
  exact trace.sound links _ _ align ds valid

end CoveringSystems.Census.Summary
