import CoveringSystems.MiddleTrace
import CoveringSystems.Scalar997

namespace CoveringSystems.HeightAtoms.Middle
open DivisorModel

def keys (lo hi : Nat) := ((List.range' (lo+1) (hi-lo)).filter R4.listed).map
  (fun p => (p,(R4.caps p).val))

theorem keys_join {a b c : Nat} (hab : a≤b) (hbc : b≤c) : keys a b++keys b c=keys a c := by
  unfold keys
  rw [← List.map_append,← List.filter_append]
  congr 2
  have he := List.range'_append_1 (s:=a+1) (m:=b-a) (n:=c-b)
  simpa only [show a+1+(b-a)=b+1 by omega,show b-a+(c-b)=c-a by omega] using he

theorem actual_keys {lo hi : Nat} (hs : hi≤100003) (H : Nat) :
    (R4.between lo hi H).map StrikeGrid.schedulePair=keys lo hi := by
  have spec (ns : List Nat) (small : ∀ p∈ns, p≤100003) :
      (ns.filterMap (Schedule.entry H R4.caps)).map StrikeGrid.schedulePair=
        (ns.filter R4.listed).map (fun p => (p,(R4.caps p).val)) := by
    induction ns with
    | nil => rfl
    | cons p ns ih =>
      have eq : R4.listed p=Schedule.primeTest p := Bool.eq_iff_iff.mpr
        ((R4.initial_prime_catalogue (small p (by simp))).trans (Schedule.primeTest_spec _).symm)
      have tail := ih (fun q hq => small q (by simp [hq]))
      cases hb : Schedule.primeTest p <;> simp [Schedule.entry,hb,tail,eq,StrikeGrid.schedulePair]
  apply spec
  intro p hp; have ⟨_,_⟩ := List.mem_range'_1.mp hp; omega

theorem join {base g s t z lo mid hi} (a : Trace base g s (keys lo mid) t)
    (b : Trace base g t (keys mid hi) z) (le1 : lo≤mid) (le2 : mid≤hi) :
    Trace base g s (keys lo hi) z := keys_join le1 le2 ▸ a.append b

theorem middle_stages {H : Nat} (depth : 60≤H) :
    ∀ b∈R4.between 997 100003 H, Scheduled b := by
  intro b mem
  obtain ⟨p,hs,eq⟩ := List.mem_filterMap.mp mem
  have ⟨lo,hi⟩ := List.mem_range'_1.mp hs
  obtain ⟨hp,pr,_⟩ := R4.entry_info eq
  have hd : b.depth=H := by unfold Schedule.entry at eq; split at eq <;> cases eq; rfl
  unfold Scheduled; rw [hd,hp]
  exact ⟨eq,(R4.initial_prime_catalogue (by omega)).mpr pr,by omega,depth⟩

end CoveringSystems.HeightAtoms.Middle
