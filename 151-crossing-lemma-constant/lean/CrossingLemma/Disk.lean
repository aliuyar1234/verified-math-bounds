import CrossingLemma.DiskModel
import CrossingLemma.DiskNone
import CrossingLemma.DiskFirst
import CrossingLemma.DiskSecond
import CrossingLemma.DiskThird
import CrossingLemma.Columns0Whole
import CrossingLemma.Columns0Shared
import CrossingLemma.Columns1Whole
import CrossingLemma.Columns1Shared
import CrossingLemma.Columns2Whole
import CrossingLemma.Columns2Shared

namespace CrossingLemma.Disk
theorem certified_groups {sh x y z} (sel : Selection sh x y z) : good boolLogic sh (reader x y z) = true := by
  cases sel with
  | none hx hy hz =>
    exact testCube_sound (cache_certificate validColumns0Whole validColumns1Whole validColumns2Whole packedNone)
      (by decide +kernel) hx hy hz
  | first hx hy hz =>
    exact testCube_sound (cache_certificate validColumns0Shared validColumns1Whole validColumns2Whole packedFirst)
      (by decide +kernel) hx hy hz
  | second hx hy hz =>
    exact testCube_sound (cache_certificate validColumns0Whole validColumns1Shared validColumns2Whole packedSecond)
      (by decide +kernel) hx hy hz
  | third hx hy hz =>
    exact testCube_sound (cache_certificate validColumns0Whole validColumns1Whole validColumns2Shared packedThird)
      (by decide +kernel) hx hy hz

theorem finite_disk_signature {sh x y z} (sel : Selection sh x y z) (cap : capacity x y z) :
    (if sh then 1 else 2) ≤ ports x y z ∧
      (ports x y z ≤ (if sh then 2 else 3) → 2 ≤ score x y z) :=
  signature_of_good (certified_groups sel) cap
end CrossingLemma.Disk
