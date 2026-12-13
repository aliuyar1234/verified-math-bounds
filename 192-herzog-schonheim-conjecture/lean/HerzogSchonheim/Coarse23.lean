module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 23 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse23 : Cover where
  core := [8,9,10,14,15,21,25,35,49]
  gens := [21,25,27,28,30,32,35,36,40,45,48,49,184,207,230,322,345]
  odd :=
    .split [3,23]
      (.leaf [21,27,30,36,45,48,184,207,230,322,345])
      (.split [5]
        (.leaf [25,30,35,40,45,230,345])
        (.split [7]
          (.leaf [21,28,35,49,322])
          (.split [5,7]
            (.leaf [21,28,30,35,40,45,50,230,322,345])
            (.split [3,7]
              (.leaf [21,28,30,36,45,48,54,322,345,414,552])
              (.leaf [28,30,36,40,42,45,48,50,54,184,230,322,345,414,483])))))
  even :=
    .leaf [28,30,32,36,40,42,48,50,184,230,322,414]
  six :=
    .leaf [28,30,32,36,40,42,48,54,184,414]

set_option maxHeartbeats 60000000 in
theorem coarse23Check : coarse23.check 23 [12] [24] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
