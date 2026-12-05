import AmbidextrousSofa.CoreTables
import AmbidextrousSofa.CoreRun

namespace AmbidextrousSofa.Radix

private theorem readProperty {α} (ls : List α) (test : α → Bool) (all : ls.all test=true)
    (fallback : α) (hf : test fallback=true) (i : Nat) : test (ls.getD i fallback)=true := by
  by_cases hi : i<ls.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.all_eq_true.mp all _ (List.getElem_mem hi)
  · rwa [List.getD_eq_default _ _ (by omega)]

def firstCoreSource := CoreCatalog0000.entries.head (by decide)
def coreSourceAt (i : Nat) := (coreGroups.getD (i/32) []).getD (i%32) firstCoreSource

theorem coreSourceAt_ok (i : Nat) : (coreSourceAt i).check=true :=
  readProperty _ _ (readProperty _ _ coreGroups_valid [] rfl (i/32)) firstCoreSource
    (List.all_eq_true.mp CoreCatalog0000.valid _ (List.head_mem _)) (i%32)

def physicalCatalog : CoreCatalog := ⟨coreSourceAt,coreSourceAt_ok⟩

end AmbidextrousSofa.Radix
