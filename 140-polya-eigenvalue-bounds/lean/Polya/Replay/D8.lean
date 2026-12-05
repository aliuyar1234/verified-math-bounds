import Polya.Replay.D8.Part0
import Polya.Replay.D8.Part1
import Polya.Replay.D8.Part2
import Polya.Replay.D8.Part3
import Polya.Replay.D8.Part4
import Polya.Replay.D8.Part5
import Polya.Replay.D8.Part6
import Polya.Replay.D8.Part7
import Polya.Replay.D8.Part8
import Polya.Replay.D8.Part9
import Polya.Replay.D8.Part10
import Polya.Replay.D8.Part11
import Polya.Replay.D8.Part12
import Polya.Replay.D8.Part13
import Polya.Replay.D8.Part14

namespace Polya.Bernstein.D8
open Polya.GramReplay

theorem all_shells : CheckedRange model limits Polya.Shell.D8.segments 0 119 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join range0 (CheckedRange.join range1 range2)) (CheckedRange.join (CheckedRange.join range3 range4) (CheckedRange.join range5 range6))) (CheckedRange.join (CheckedRange.join (CheckedRange.join range7 range8) (CheckedRange.join range9 range10)) (CheckedRange.join (CheckedRange.join range11 range12) (CheckedRange.join range13 range14))))

theorem certificate (k : ℕ) (hk : k < 119) : Accepted model limits Polya.Shell.D8.segments k :=
  all_shells.all k (Nat.zero_le _) hk

end Polya.Bernstein.D8
