module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 11 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse11b : Cover where
  core := [8,10,14,15,18,21,25,27,35,49]
  gens := [21,25,27,28,30,32,35,36,40,45,48,49,88,110,154,165,198]
  odd :=
    .split [3]
      (.leaf [21,27,30,36,45,48,165,198,264])
      (.split [5]
        (.leaf [25,30,35,40,45,110,165])
        (.split [7,11]
          (.leaf [21,28,35,49,88,110,154,165,198,297])
          (.split [3,7]
            (.split [5,7]
              (.leaf [21,28,30,35,45,154,165])
              (.split [2,7]
                (.leaf [21,28,30,36,48,54,154,198,264])
                (.leaf [21,30,36,45,48,54,70,154,165,198,264,297])))
            (.split [5,7]
              (.leaf [28,30,35,40,42,45,50,110,154,165,231])
              (.split [2,7]
                (.split [2,5]
                  (.leaf [28,30,36,40,42,48,50,54,88,110,154,198])
                  (.leaf [28,30,36,42,48,54,88,110,154,198,231]))
                (.leaf [30,36,40,42,45,48,50,54,70,88,110,154,165,198,231,297]))))))
  even :=
    .leaf [28,30,32,36,40,42,48,50,88,110,154,198]
  six :=
    .leaf [28,30,32,36,40,42,48,54,88,198]

set_option maxHeartbeats 60000000 in
theorem coarse11bCheck : coarse11b.check 11 [9,12] [24] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
