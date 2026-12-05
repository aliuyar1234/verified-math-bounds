import Polya.Replay.D9.Part0
import Polya.Replay.D9.Part1
import Polya.Replay.D9.Part2
import Polya.Replay.D9.Part3
import Polya.Replay.D9.Part4
import Polya.Replay.D9.Part5
import Polya.Replay.D9.Part6
import Polya.Replay.D9.Part7
import Polya.Replay.D9.Part8
import Polya.Replay.D9.Part9
import Polya.Replay.D9.Part10
import Polya.Replay.D9.Part11
import Polya.Replay.D9.Part12
import Polya.Replay.D9.Part13
import Polya.Replay.D9.Part14

namespace Polya.Bernstein.D9
open Polya.GramReplay

theorem all_shells : CheckedRange model limits Polya.Shell.D9.segments 0 120 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join range0 (CheckedRange.join range1 range2)) (CheckedRange.join (CheckedRange.join range3 range4) (CheckedRange.join range5 range6))) (CheckedRange.join (CheckedRange.join (CheckedRange.join range7 range8) (CheckedRange.join range9 range10)) (CheckedRange.join (CheckedRange.join range11 range12) (CheckedRange.join range13 range14))))

theorem certificate (k : ℕ) (hk : k < 120) : Accepted model limits Polya.Shell.D9.segments k :=
  all_shells.all k (Nat.zero_le _) hk

end Polya.Bernstein.D9
