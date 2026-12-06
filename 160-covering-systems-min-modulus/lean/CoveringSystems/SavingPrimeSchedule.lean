import CoveringSystems.SavingBroadStep

namespace CoveringSystems.SavingLedger.Broad
open DivisorModel PrimeStage RoughStage FarBand Census.Summary HeightAtoms

theorem single {p a start stop H} (small : stop≤100003) (depth : 60≤H) (key : Middle.keys start stop=[(p,a)]) :
    ∃ b,R4.between start stop H=[b] ∧ b.prime=p ∧ PrimeIndex.IsPrime p ∧ b.δ=(a:Rat)/10000 ∧ 60≤b.depth := by
  have K:=(Middle.actual_keys (lo:=start) small H).trans key
  have L (xs : List PrimeStage) (hit : xs.map StrikeGrid.schedulePair=[(p,a)]) :
      ∃ b,xs=[b] ∧ b.prime=p ∧ (R4.caps b.prime).val=a := by
    cases xs with
    | nil => simp at hit
    | cons b tail =>
      obtain ⟨eq,empty⟩:=List.cons.inj hit
      have done:=List.map_eq_nil_iff.mp empty
      exact ⟨b,by simp [done],(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩
  obtain ⟨b,span,bp,cap⟩:=L _ K
  have mem : b∈R4.between start stop H := by rw [span]; simp
  obtain ⟨q,_,entry⟩:=List.mem_filterMap.mp mem
  obtain ⟨eq,pr,rate⟩:=R4.entry_info entry
  have bd : b.depth=H := by unfold Schedule.entry at entry; split at entry <;> cases entry; rfl
  exact ⟨b,span,bp,bp ▸ eq ▸ pr,by simpa only [←eq,cap] using rate,bd ▸ depth⟩

theorem scheduled {p q a k start stop H : Nat} (order : start≤stop) (small : stop≤100003) (big : 29≤p)
    (later : p<q) (cap : a≤5000) (short : k≤60) (depth : 60≤H) (key : Middle.keys start stop=[(p,a)])
    {g : Grid} (sort : g.sorted) (found : g.located) {old new : Columns}
    (valid : Valid g (R4.between stop 300000000 H) q old)
    (checks : rangeOK (test p a k g old new) 0 (g.size+1)=true) :
    Valid g (R4.between start 300000000 H) p new := by
  obtain ⟨b,span,bp,pr,rate,deep⟩:=single small depth key
  rw [StrikeGrid.between_append order (by omega : stop≤300000000) H,span,List.singleton_append]
  exact one b pr big bp rate cap deep short later _ sort found valid checks

theorem far_start {H : Nat} (depth : 60≤H) {g : Grid} {v : Columns} (old : FarBand.Valid g (R4.between 100003 300000000 H) v) :
    Valid g (R4.between 100003 300000000 H) 100004 (fromFar v) := by
  apply far_origin old; intro b hb
  obtain ⟨q,hq,entry⟩:=List.mem_filterMap.mp hb
  have key:=(R4.entry_info entry).1
  have low:=(List.mem_range'_1.mp hq).1
  have bd : b.depth=H := by unfold Schedule.entry at entry; split at entry <;> cases entry; rfl
  exact ⟨by omega,by omega⟩

end CoveringSystems.SavingLedger.Broad
