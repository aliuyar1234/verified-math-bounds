module

public import HerzogSchonheim.SupportCount

/-! # The mixed tail after projection to the three smallest primes -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def pureR (p : ℕ) : List ℕ := [20,24,25,27,30,32,36,45,75,105,15*p,112,16*p]

def pure11 : Plan :=
  .split [3,11]
    (.leaf [24,27,30,36,45,165,176,220,275])
    (.split [5,11]
      (.leaf [20,25,30,45,165,176,264,396,594])
      (.split [2,7]
        (.leaf [20,24,30,32,36,54,176])
        (.leaf [20,24,30,36,45,54,165,176])))

set_option maxHeartbeats 26000000 in
theorem pure11check : pure11.check 11 (pureR 11) = true := by decide +kernel

def pure13 : Plan :=
  .split [3,13]
    (.leaf [24,27,30,36,45,195,208,260,325])
    (.split [3,5]
      (.split [5,13]
        (.leaf [20,25,30,45,195,312,468,702])
        (.leaf [20,24,30,36,45,54,195]))
      (.leaf [20,24,30,32,36,54,195,208,325]))

set_option maxHeartbeats 26000000 in
theorem pure13check : pure13.check 13 (pureR 13) = true := by decide +kernel

def pure17 : Plan :=
  .split [3,17]
    (.leaf [24,27,30,36,45,255,272,340,425])
    (.split [5,17]
      (.leaf [20,25,30,45,255,272,408,612,918])
      (.split [2,7]
        (.leaf [20,24,30,32,36,54,272])
        (.leaf [20,24,30,36,45,54,255,272])))

set_option maxHeartbeats 26000000 in
theorem pure17check : pure17.check 17 (pureR 17) = true := by decide +kernel

def pure19 : Plan :=
  .split [3,19]
    (.leaf [24,27,30,36,45,285,304,380,475])
    (.split [5,19]
      (.leaf [20,25,30,45,285,304,456,684,1026])
      (.leaf [20,24,30,32,36,45,54,285,304]))

set_option maxHeartbeats 26000000 in
theorem pure19check : pure19.check 19 (pureR 19) = true := by decide +kernel

def pure23 : Plan :=
  .split [3,23]
    (.leaf [24,27,30,36,45,345,368,460,575])
    (.split [5,23]
      (.leaf [20,25,30,45,345,368,552,828,1242])
      (.leaf [20,24,30,32,36,45,54,345,368]))

set_option maxHeartbeats 26000000 in
theorem pure23check : pure23.check 23 (pureR 23) = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
