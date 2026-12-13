module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 13 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse13 : Cover where
  core := [8,9,10,14,15,21,25,35,49]
  gens := [21,25,27,28,30,32,35,36,40,45,48,49,104,117,130,182,195]
  odd :=
    .split [3]
      (.leaf [21,27,30,36,45,48,117,195,312])
      (.split [5]
        (.leaf [25,30,35,40,45,130,195])
        (.split [7,13]
          (.leaf [21,28,35,49,104,117,130,182,195])
          (.split [3,7]
            (.split [5,7]
              (.leaf [21,28,30,35,45,182,195])
              (.split [2,7]
                (.leaf [21,28,30,36,48,54,182,234,312])
                (.leaf [21,30,36,45,48,54,70,117,182,195,312])))
            (.split [5,7]
              (.leaf [28,30,35,40,42,45,50,130,182,195,273])
              (.split [2,7]
                (.leaf [28,30,36,40,42,48,50,54,104,130,182,234,273])
                (.leaf [30,36,40,42,45,48,50,54,70,104,117,130,182,195,273]))))))
  even :=
    .leaf [28,30,32,36,40,42,48,50,104,130,182,234]
  six :=
    .leaf [28,30,32,36,40,42,48,54,104,234]

set_option maxHeartbeats 60000000 in
theorem coarse13Check : coarse13.check 13 [12] [24] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
