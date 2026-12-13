module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 11 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse11 : Cover where
  core := [8,9,10,14,15,21,25,35,49]
  gens := [21,25,27,28,32,35,36,40,45,48,49,60,88,99,110,154,165]
  odd :=
    .split [3]
      (.leaf [21,27,36,45,48,60,75,99,165,264])
      (.split [5,11]
        (.leaf [25,35,40,45,60,88,99,110,154,165,231])
        (.split [3,11]
          (.leaf [21,36,45,48,54,60,75,88,99,110,154,165])
          (.split [2,11]
            (.leaf [28,36,40,42,48,50,54,60,88,110,154,165,198,231])
            (.split [3,7]
              (.split [5,7]
                (.leaf [21,28,35,45,49,60,75,154,165])
                (.leaf [21,28,36,45,48,54,60,75,154,165,198,264]))
              (.split [2,7]
                (.leaf [28,35,36,40,42,48,50,54,60,110,154,198,231,264])
                (.leaf [35,36,40,42,45,48,50,54,60,75,110,154,165,198,231,264]))))))
  even :=
    .leaf [28,32,36,40,42,48,50,60,88,110,154,198]
  six :=
    .leaf [28,32,36,40,42,48,54,60,88,198,330]

set_option maxHeartbeats 60000000 in
theorem coarse11Check : coarse11.check 11 [12] [24,30] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
