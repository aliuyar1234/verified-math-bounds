import Polya.Replay.D2.Part0
import Polya.Replay.D2.Part1
import Polya.Replay.D2.Part2
import Polya.Replay.D2.Part3
import Polya.Replay.D2.Part4
import Polya.Replay.D2.Part5
import Polya.Replay.D2.Part6
import Polya.Replay.D2.Part7
import Polya.Replay.D2.Part8
import Polya.Replay.D2.Part9
import Polya.Replay.D2.Part10
import Polya.Replay.D2.Part11
import Polya.Replay.D2.Part12
import Polya.Replay.D2.Part13
import Polya.Replay.D2.Part14
import Polya.Replay.D2.Part15
import Polya.Replay.D2.Part16
import Polya.Replay.D2.Part17
import Polya.Replay.D2.Part18
import Polya.Replay.D2.Part19

namespace Polya.Bernstein.D2
open Polya.GramReplay

theorem all_shells : CheckedRange model limits Polya.Shell.D2.segments 0 154 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.join range0 range1) (CheckedRange.join range2 (CheckedRange.join range3 range4))) (CheckedRange.join (CheckedRange.join range5 range6) (CheckedRange.join range7 (CheckedRange.join range8 range9)))) (CheckedRange.join (CheckedRange.join (CheckedRange.join range10 range11) (CheckedRange.join range12 (CheckedRange.join range13 range14))) (CheckedRange.join (CheckedRange.join range15 range16) (CheckedRange.join range17 (CheckedRange.join range18 range19)))))

theorem certificate (k : ℕ) (hk : k < 154) : Accepted model limits Polya.Shell.D2.segments k :=
  all_shells.all k (Nat.zero_le _) hk

end Polya.Bernstein.D2
