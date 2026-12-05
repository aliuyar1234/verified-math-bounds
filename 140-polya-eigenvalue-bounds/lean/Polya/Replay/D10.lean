import Polya.Replay.D10.Part0
import Polya.Replay.D10.Part1
import Polya.Replay.D10.Part2
import Polya.Replay.D10.Part3
import Polya.Replay.D10.Part4
import Polya.Replay.D10.Part5
import Polya.Replay.D10.Part6
import Polya.Replay.D10.Part7
import Polya.Replay.D10.Part8
import Polya.Replay.D10.Part9
import Polya.Replay.D10.Part10
import Polya.Replay.D10.Part11
import Polya.Replay.D10.Part12
import Polya.Replay.D10.Part13
import Polya.Replay.D10.Part14
import Polya.Replay.D10.Part15
import Polya.Replay.D10.Part16
import Polya.Replay.D10.Part17
import Polya.Replay.D10.Part18
import Polya.Replay.D10.Part19
import Polya.Replay.D10.Part20
import Polya.Replay.D10.Part21
import Polya.Replay.D10.Part22

namespace Polya.Bernstein.D10
open Polya.GramReplay

theorem all_shells : CheckedRange model limits Polya.Shell.D10.segments 0 179 :=
  (CheckedRange.join (CheckedRange.join (CheckedRange.join (CheckedRange.join range0 range1) (CheckedRange.join range2 (CheckedRange.join range3 range4))) (CheckedRange.join (CheckedRange.join range5 (CheckedRange.join range6 range7)) (CheckedRange.join range8 (CheckedRange.join range9 range10)))) (CheckedRange.join (CheckedRange.join (CheckedRange.join range11 (CheckedRange.join range12 range13)) (CheckedRange.join range14 (CheckedRange.join range15 range16))) (CheckedRange.join (CheckedRange.join range17 (CheckedRange.join range18 range19)) (CheckedRange.join range20 (CheckedRange.join range21 range22)))))

theorem certificate (k : ℕ) (hk : k < 179) : Accepted model limits Polya.Shell.D10.segments k :=
  all_shells.all k (Nat.zero_le _) hk

end Polya.Bernstein.D10
