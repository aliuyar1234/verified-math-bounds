import Hadwiger.Boxes

namespace Hadwiger

namespace QuarterBoxes
def denominator : ℤ := 4

private def table : Array GridBox := #[
  ⟨![1, 0, 0, 0], ![3, 0, 2, 0]⟩,
  ⟨![1, 0, 2, 0], ![3, 0, 4, 0]⟩,
  ⟨![0, 0, 1, 0], ![0, 2, 3, 0]⟩,
  ⟨![0, 2, 1, 0], ![0, 4, 3, 0]⟩,
  ⟨![4, 0, 1, 0], ![4, 2, 3, 0]⟩,
  ⟨![4, 2, 1, 0], ![4, 4, 3, 0]⟩,
  ⟨![0, 1, 0, 0], ![2, 3, 0, 0]⟩,
  ⟨![2, 1, 0, 0], ![4, 3, 0, 0]⟩,
  ⟨![0, 1, 4, 0], ![2, 3, 4, 0]⟩,
  ⟨![2, 1, 4, 0], ![4, 3, 4, 0]⟩,
  ⟨![1, 4, 0, 0], ![3, 4, 2, 0]⟩,
  ⟨![1, 4, 2, 0], ![3, 4, 4, 0]⟩,
  ⟨![0, 0, 1, 1], ![0, 0, 3, 3]⟩,
  ⟨![0, 4, 1, 1], ![0, 4, 3, 3]⟩,
  ⟨![4, 0, 1, 1], ![4, 0, 3, 3]⟩,
  ⟨![4, 4, 1, 1], ![4, 4, 3, 3]⟩,
  ⟨![0, 1, 0, 1], ![0, 3, 0, 3]⟩,
  ⟨![0, 1, 4, 1], ![0, 3, 4, 3]⟩,
  ⟨![4, 1, 0, 1], ![4, 3, 0, 3]⟩,
  ⟨![4, 1, 4, 1], ![4, 3, 4, 3]⟩,
  ⟨![0, 0, 0, 1], ![2, 0, 0, 3]⟩,
  ⟨![2, 0, 0, 1], ![4, 0, 0, 3]⟩,
  ⟨![0, 0, 4, 1], ![2, 0, 4, 3]⟩,
  ⟨![2, 0, 4, 1], ![4, 0, 4, 3]⟩,
  ⟨![0, 4, 0, 1], ![2, 4, 0, 3]⟩,
  ⟨![2, 4, 0, 1], ![4, 4, 0, 3]⟩,
  ⟨![0, 4, 4, 1], ![2, 4, 4, 3]⟩,
  ⟨![2, 4, 4, 1], ![4, 4, 4, 3]⟩,
  ⟨![1, 0, 0, 4], ![3, 0, 2, 4]⟩,
  ⟨![1, 0, 2, 4], ![3, 0, 4, 4]⟩,
  ⟨![0, 0, 1, 4], ![0, 2, 3, 4]⟩,
  ⟨![0, 2, 1, 4], ![0, 4, 3, 4]⟩,
  ⟨![4, 0, 1, 4], ![4, 2, 3, 4]⟩,
  ⟨![4, 2, 1, 4], ![4, 4, 3, 4]⟩,
  ⟨![0, 1, 0, 4], ![2, 3, 0, 4]⟩,
  ⟨![2, 1, 0, 4], ![4, 3, 0, 4]⟩,
  ⟨![0, 1, 4, 4], ![2, 3, 4, 4]⟩,
  ⟨![2, 1, 4, 4], ![4, 3, 4, 4]⟩,
  ⟨![1, 4, 0, 4], ![3, 4, 2, 4]⟩,
  ⟨![1, 4, 2, 4], ![3, 4, 4, 4]⟩,
  ⟨![0, 0, 1, 0], ![1, 0, 3, 1]⟩,
  ⟨![3, 0, 1, 0], ![4, 0, 3, 1]⟩,
  ⟨![0, 1, 0, 0], ![0, 3, 1, 1]⟩,
  ⟨![0, 1, 3, 0], ![0, 3, 4, 1]⟩,
  ⟨![4, 1, 0, 0], ![4, 3, 1, 1]⟩,
  ⟨![4, 1, 3, 0], ![4, 3, 4, 1]⟩,
  ⟨![1, 0, 0, 0], ![3, 1, 0, 1]⟩,
  ⟨![1, 3, 0, 0], ![3, 4, 0, 1]⟩,
  ⟨![1, 0, 4, 0], ![3, 1, 4, 1]⟩,
  ⟨![1, 3, 4, 0], ![3, 4, 4, 1]⟩,
  ⟨![0, 4, 1, 0], ![1, 4, 3, 1]⟩,
  ⟨![3, 4, 1, 0], ![4, 4, 3, 1]⟩,
  ⟨![0, 0, 0, 1], ![0, 1, 1, 3]⟩,
  ⟨![0, 0, 3, 1], ![0, 1, 4, 3]⟩,
  ⟨![0, 0, 1, 3], ![1, 0, 3, 4]⟩,
  ⟨![0, 3, 0, 1], ![0, 4, 1, 3]⟩,
  ⟨![0, 3, 3, 1], ![0, 4, 4, 3]⟩,
  ⟨![0, 4, 1, 3], ![1, 4, 3, 4]⟩,
  ⟨![4, 0, 0, 1], ![4, 1, 1, 3]⟩,
  ⟨![4, 0, 3, 1], ![4, 1, 4, 3]⟩,
  ⟨![3, 0, 1, 3], ![4, 0, 3, 4]⟩,
  ⟨![4, 3, 0, 1], ![4, 4, 1, 3]⟩,
  ⟨![4, 3, 3, 1], ![4, 4, 4, 3]⟩,
  ⟨![3, 4, 1, 3], ![4, 4, 3, 4]⟩,
  ⟨![0, 1, 0, 3], ![0, 3, 1, 4]⟩,
  ⟨![0, 1, 3, 3], ![0, 3, 4, 4]⟩,
  ⟨![4, 1, 0, 3], ![4, 3, 1, 4]⟩,
  ⟨![4, 1, 3, 3], ![4, 3, 4, 4]⟩,
  ⟨![1, 0, 0, 3], ![3, 1, 0, 4]⟩,
  ⟨![1, 0, 4, 3], ![3, 1, 4, 4]⟩,
  ⟨![1, 3, 0, 3], ![3, 4, 0, 4]⟩,
  ⟨![1, 3, 4, 3], ![3, 4, 4, 4]⟩,
  ⟨![0, 0, 0, 0], ![1, 1, 1, 1]⟩,
  ⟨![0, 0, 0, 3], ![1, 1, 1, 4]⟩,
  ⟨![0, 0, 3, 0], ![1, 1, 4, 1]⟩,
  ⟨![0, 0, 3, 3], ![1, 1, 4, 4]⟩,
  ⟨![0, 3, 0, 0], ![1, 4, 1, 1]⟩,
  ⟨![0, 3, 0, 3], ![1, 4, 1, 4]⟩,
  ⟨![0, 3, 3, 0], ![1, 4, 4, 1]⟩,
  ⟨![0, 3, 3, 3], ![1, 4, 4, 4]⟩,
  ⟨![3, 0, 0, 0], ![4, 1, 1, 1]⟩,
  ⟨![3, 0, 0, 3], ![4, 1, 1, 4]⟩,
  ⟨![3, 0, 3, 0], ![4, 1, 4, 1]⟩,
  ⟨![3, 0, 3, 3], ![4, 1, 4, 4]⟩,
  ⟨![3, 3, 0, 0], ![4, 4, 1, 1]⟩,
  ⟨![3, 3, 0, 3], ![4, 4, 1, 4]⟩,
  ⟨![3, 3, 3, 0], ![4, 4, 4, 1]⟩,
  ⟨![3, 3, 3, 3], ![4, 4, 4, 4]⟩]

def boxes (i : Fin 88) : GridBox := table[i.val]'(by exact i.isLt)

private def square0100 : Partition 88 :=
  (.split 2 1 (.split 3 1 (.leaf 72) (.split 3 3 (.leaf 52) (.leaf 73))) (.split 2 3 (.split 3 1 (.leaf 40) (.split 3 3 (.leaf 12) (.leaf 54))) (.split 3 1 (.leaf 74) (.split 3 3 (.leaf 53) (.leaf 75)))))

private def square0101 : Partition 88 :=
  (.split 2 1 (.split 3 1 (.leaf 76) (.split 3 3 (.leaf 55) (.leaf 77))) (.split 2 3 (.split 3 1 (.leaf 50) (.split 3 3 (.leaf 13) (.leaf 57))) (.split 3 1 (.leaf 78) (.split 3 3 (.leaf 56) (.leaf 79)))))

private def square0110 : Partition 88 :=
  (.split 2 1 (.split 3 1 (.leaf 80) (.split 3 3 (.leaf 58) (.leaf 81))) (.split 2 3 (.split 3 1 (.leaf 41) (.split 3 3 (.leaf 14) (.leaf 60))) (.split 3 1 (.leaf 82) (.split 3 3 (.leaf 59) (.leaf 83)))))

private def square0111 : Partition 88 :=
  (.split 2 1 (.split 3 1 (.leaf 84) (.split 3 3 (.leaf 61) (.leaf 85))) (.split 2 3 (.split 3 1 (.leaf 51) (.split 3 3 (.leaf 15) (.leaf 63))) (.split 3 1 (.leaf 86) (.split 3 3 (.leaf 62) (.leaf 87)))))

private def square0200 : Partition 88 :=
  (.split 1 1 (.split 3 1 (.leaf 72) (.split 3 3 (.leaf 52) (.leaf 73))) (.split 1 3 (.split 3 1 (.leaf 42) (.split 3 3 (.leaf 16) (.leaf 64))) (.split 3 1 (.leaf 76) (.split 3 3 (.leaf 55) (.leaf 77)))))

private def square0201 : Partition 88 :=
  (.split 1 1 (.split 3 1 (.leaf 74) (.split 3 3 (.leaf 53) (.leaf 75))) (.split 1 3 (.split 3 1 (.leaf 43) (.split 3 3 (.leaf 17) (.leaf 65))) (.split 3 1 (.leaf 78) (.split 3 3 (.leaf 56) (.leaf 79)))))

private def square0210 : Partition 88 :=
  (.split 1 1 (.split 3 1 (.leaf 80) (.split 3 3 (.leaf 58) (.leaf 81))) (.split 1 3 (.split 3 1 (.leaf 44) (.split 3 3 (.leaf 18) (.leaf 66))) (.split 3 1 (.leaf 84) (.split 3 3 (.leaf 61) (.leaf 85)))))

private def square0211 : Partition 88 :=
  (.split 1 1 (.split 3 1 (.leaf 82) (.split 3 3 (.leaf 59) (.leaf 83))) (.split 1 3 (.split 3 1 (.leaf 45) (.split 3 3 (.leaf 19) (.leaf 67))) (.split 3 1 (.leaf 86) (.split 3 3 (.leaf 62) (.leaf 87)))))

private def square0300 : Partition 88 :=
  (.split 2 1 (.split 1 2 (.split 1 1 (.leaf 72) (.leaf 42)) (.split 1 3 (.leaf 42) (.leaf 76))) (.split 2 3 (.split 1 2 (.leaf 2) (.leaf 3)) (.split 1 2 (.split 1 1 (.leaf 74) (.leaf 43)) (.split 1 3 (.leaf 43) (.leaf 78)))))

private def square0301 : Partition 88 :=
  (.split 2 1 (.split 1 2 (.split 1 1 (.leaf 73) (.leaf 64)) (.split 1 3 (.leaf 64) (.leaf 77))) (.split 2 3 (.split 1 2 (.leaf 30) (.leaf 31)) (.split 1 2 (.split 1 1 (.leaf 75) (.leaf 65)) (.split 1 3 (.leaf 65) (.leaf 79)))))

private def square0310 : Partition 88 :=
  (.split 2 1 (.split 1 2 (.split 1 1 (.leaf 80) (.leaf 44)) (.split 1 3 (.leaf 44) (.leaf 84))) (.split 2 3 (.split 1 2 (.leaf 4) (.leaf 5)) (.split 1 2 (.split 1 1 (.leaf 82) (.leaf 45)) (.split 1 3 (.leaf 45) (.leaf 86)))))

private def square0311 : Partition 88 :=
  (.split 2 1 (.split 1 2 (.split 1 1 (.leaf 81) (.leaf 66)) (.split 1 3 (.leaf 66) (.leaf 85))) (.split 2 3 (.split 1 2 (.leaf 32) (.leaf 33)) (.split 1 2 (.split 1 1 (.leaf 83) (.leaf 67)) (.split 1 3 (.leaf 67) (.leaf 87)))))

private def square1200 : Partition 88 :=
  (.split 3 1 (.split 0 2 (.split 0 1 (.leaf 72) (.leaf 46)) (.split 0 3 (.leaf 46) (.leaf 80))) (.split 3 3 (.split 0 2 (.leaf 20) (.leaf 21)) (.split 0 2 (.split 0 1 (.leaf 73) (.leaf 68)) (.split 0 3 (.leaf 68) (.leaf 81)))))

private def square1201 : Partition 88 :=
  (.split 3 1 (.split 0 2 (.split 0 1 (.leaf 74) (.leaf 48)) (.split 0 3 (.leaf 48) (.leaf 82))) (.split 3 3 (.split 0 2 (.leaf 22) (.leaf 23)) (.split 0 2 (.split 0 1 (.leaf 75) (.leaf 69)) (.split 0 3 (.leaf 69) (.leaf 83)))))

private def square1210 : Partition 88 :=
  (.split 3 1 (.split 0 2 (.split 0 1 (.leaf 76) (.leaf 47)) (.split 0 3 (.leaf 47) (.leaf 84))) (.split 3 3 (.split 0 2 (.leaf 24) (.leaf 25)) (.split 0 2 (.split 0 1 (.leaf 77) (.leaf 70)) (.split 0 3 (.leaf 70) (.leaf 85)))))

private def square1211 : Partition 88 :=
  (.split 3 1 (.split 0 2 (.split 0 1 (.leaf 78) (.leaf 49)) (.split 0 3 (.leaf 49) (.leaf 86))) (.split 3 3 (.split 0 2 (.leaf 26) (.leaf 27)) (.split 0 2 (.split 0 1 (.leaf 79) (.leaf 71)) (.split 0 3 (.leaf 71) (.leaf 87)))))

private def square1300 : Partition 88 :=
  (.split 0 1 (.split 2 2 (.split 2 1 (.leaf 72) (.leaf 40)) (.split 2 3 (.leaf 40) (.leaf 74))) (.split 0 3 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 2 1 (.leaf 80) (.leaf 41)) (.split 2 3 (.leaf 41) (.leaf 82)))))

private def square1301 : Partition 88 :=
  (.split 0 1 (.split 2 2 (.split 2 1 (.leaf 73) (.leaf 54)) (.split 2 3 (.leaf 54) (.leaf 75))) (.split 0 3 (.split 2 2 (.leaf 28) (.leaf 29)) (.split 2 2 (.split 2 1 (.leaf 81) (.leaf 60)) (.split 2 3 (.leaf 60) (.leaf 83)))))

private def square1310 : Partition 88 :=
  (.split 0 1 (.split 2 2 (.split 2 1 (.leaf 76) (.leaf 50)) (.split 2 3 (.leaf 50) (.leaf 78))) (.split 0 3 (.split 2 2 (.leaf 10) (.leaf 11)) (.split 2 2 (.split 2 1 (.leaf 84) (.leaf 51)) (.split 2 3 (.leaf 51) (.leaf 86)))))

private def square1311 : Partition 88 :=
  (.split 0 1 (.split 2 2 (.split 2 1 (.leaf 77) (.leaf 57)) (.split 2 3 (.leaf 57) (.leaf 79))) (.split 0 3 (.split 2 2 (.leaf 38) (.leaf 39)) (.split 2 2 (.split 2 1 (.leaf 85) (.leaf 63)) (.split 2 3 (.leaf 63) (.leaf 87)))))

private def square2300 : Partition 88 :=
  (.split 1 1 (.split 0 2 (.split 0 1 (.leaf 72) (.leaf 46)) (.split 0 3 (.leaf 46) (.leaf 80))) (.split 1 3 (.split 0 2 (.leaf 6) (.leaf 7)) (.split 0 2 (.split 0 1 (.leaf 76) (.leaf 47)) (.split 0 3 (.leaf 47) (.leaf 84)))))

private def square2301 : Partition 88 :=
  (.split 1 1 (.split 0 2 (.split 0 1 (.leaf 73) (.leaf 68)) (.split 0 3 (.leaf 68) (.leaf 81))) (.split 1 3 (.split 0 2 (.leaf 34) (.leaf 35)) (.split 0 2 (.split 0 1 (.leaf 77) (.leaf 70)) (.split 0 3 (.leaf 70) (.leaf 85)))))

private def square2310 : Partition 88 :=
  (.split 1 1 (.split 0 2 (.split 0 1 (.leaf 74) (.leaf 48)) (.split 0 3 (.leaf 48) (.leaf 82))) (.split 1 3 (.split 0 2 (.leaf 8) (.leaf 9)) (.split 0 2 (.split 0 1 (.leaf 78) (.leaf 49)) (.split 0 3 (.leaf 49) (.leaf 86)))))

private def square2311 : Partition 88 :=
  (.split 1 1 (.split 0 2 (.split 0 1 (.leaf 75) (.leaf 69)) (.split 0 3 (.leaf 69) (.leaf 83))) (.split 1 3 (.split 0 2 (.leaf 36) (.leaf 37)) (.split 0 2 (.split 0 1 (.leaf 79) (.leaf 71)) (.split 0 3 (.leaf 71) (.leaf 87)))))

private def trees : Fin 4 → Fin 4 → Bool → Bool → Partition 88
  | 0, 1, false, false => square0100
  | 0, 1, false, true => square0101
  | 0, 1, true, false => square0110
  | 0, 1, true, true => square0111
  | 0, 2, false, false => square0200
  | 0, 2, false, true => square0201
  | 0, 2, true, false => square0210
  | 0, 2, true, true => square0211
  | 0, 3, false, false => square0300
  | 0, 3, false, true => square0301
  | 0, 3, true, false => square0310
  | 0, 3, true, true => square0311
  | 1, 2, false, false => square1200
  | 1, 2, false, true => square1201
  | 1, 2, true, false => square1210
  | 1, 2, true, true => square1211
  | 1, 3, false, false => square1300
  | 1, 3, false, true => square1301
  | 1, 3, true, false => square1310
  | 1, 3, true, true => square1311
  | 2, 3, false, false => square2300
  | 2, 3, false, true => square2301
  | 2, 3, true, false => square2310
  | 2, 3, true, true => square2311
  | _, _, _, _ => .leaf 0

set_option maxHeartbeats 0 in
private theorem checked : ∀ i j a b, i < j → (trees i j a b).check boxes (face denominator i j a b) = true := by
  decide

theorem covers {x : Point} (hx : Skeleton x) : ∃ i, (boxes i).Contains denominator x :=
  hx.cover denominator (by decide) boxes trees checked

theorem widths : ∀ i, (∀ k, (boxes i).lo k ≤ (boxes i).hi k) ∧ (boxes i).width = denominator := by
  decide

end QuarterBoxes

end Hadwiger
