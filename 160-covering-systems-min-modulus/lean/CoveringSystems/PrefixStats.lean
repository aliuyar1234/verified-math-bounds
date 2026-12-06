import CoveringSystems.PrimeCatalogue

namespace CoveringSystems.R4

structure Stats where
  count : Nat
  mean : Nat
  third : Nat
  deriving DecidableEq, Repr

def startStats : Stats := ⟨0,2^54,1024⟩

def advance (s : Stats) (p : Nat) : Stats :=
  if listed p then
    let v := 10000-(caps p).val
    let t := p-1
    let d := v*t
    let d3 := d*t^2
    ⟨s.count+1,(s.mean*(d+10000)+d-1)/d,
      s.third+(s.third*10000*(7*t^2+12*t+6)+d3-1)/d3⟩
  else s

def statsBlock (lo len : Nat) (s : Stats) := (List.range' lo len).foldl advance s

theorem block_append (lo a b : Nat) (s : Stats) :
    statsBlock lo (a+b) s = statsBlock (lo+a) b (statsBlock lo a s) := by
  unfold statsBlock
  rw [← List.range'_append (m := a) (n := b),Nat.one_mul,List.foldl_append]

theorem block_agrees {lo len : Nat} (h : checkBlock lo len = true) {n : Nat}
    (hl : lo ≤ n) (hu : n < lo+len) : listed n = checkPrime n := by
  exact beq_iff_eq.mp (List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hl,hu⟩))

end CoveringSystems.R4
