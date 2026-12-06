import CoveringSystems.MiddleBlocks

namespace CoveringSystems.StrikeGrid

theorem trace_valid (t : Trace r keys z) (pre bs : List PrimeStage) (v : Valid pre r)
    (aligned : bs.map schedulePair=keys)
    (stages : ∀ b∈bs, terms b.prime≤b.depth ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000) :
    Valid (pre++bs) z := by
  induction t generalizing pre bs with
  | nil =>
    cases bs with
    | nil => simpa only [List.append_nil] using v
    | cons => simp at aligned
  | @cons r s z p a xs step tail ih =>
    cases bs with
    | nil => simp at aligned
    | cons b bs =>
      obtain ⟨eq,eqs⟩ := List.cons.inj aligned
      obtain ⟨hp,ha⟩ := Prod.mk.inj eq
      subst p; subst a
      obtain ⟨hd,hc⟩ := stages b (by simp)
      have good := step_valid pre r s v b (Nat.le_of_lt_succ (R4.caps b.prime).isLt) hc hd step
      simpa only [List.append_assoc,List.singleton_append] using ih (pre++[b]) bs good eqs (fun q hq => stages q (by simp [hq]))

theorem mean997 {H : Nat} (depth : 60≤H) :
    HeightAtoms.Middle.MeanOK (R4.finiteStages 997 H) 273544877288365023 := by
  have stages (b : PrimeStage) (h : b ∈ R4.finiteStages 997 H) :
      terms b.prime≤b.depth ∧ b.δ=(((R4.caps b.prime).val : Nat) : Rat)/10000 := by
    obtain ⟨p,_,he⟩ := List.mem_filterMap.mp h
    obtain ⟨eq,_,hc⟩ := R4.entry_info he
    have d : b.depth=H := by unfold Schedule.entry at he; split at he <;> cases he; rfl
    rw [d,eq]; exact ⟨by unfold terms; grind,hc⟩
  have h := trace_valid Rows.fullTrace [] (R4.finiteStages 997 H) initial_valid (pairs_at_997 H) stages
  have upper := h.1
  rw [List.nil_append,show Rows.r997.mean=273544877288365023 by rfl] at upper
  exact upper

theorem rawSum_append (pre bs cs : List PrimeStage) :
    rawSum pre (bs++cs)=rawSum pre bs+rawSum (pre++bs) cs := by
  induction bs generalizing pre with
  | nil => simp [rawSum,Rat.zero_add]
  | cons b bs ih =>
    simp only [List.cons_append,rawSum,ih,List.append_assoc,List.nil_append,Rat.add_assoc]

end CoveringSystems.StrikeGrid
