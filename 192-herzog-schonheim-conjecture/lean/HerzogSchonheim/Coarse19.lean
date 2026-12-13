module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 19 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse19 : Cover where
  core := [8,9,10,14,15,21,25,35,49]
  gens := [21,25,27,28,30,32,35,36,40,45,48,49,152,171,190,266,285]
  odd :=
    .split [3,19]
      (.leaf [21,27,30,36,45,48,152,171,190,266,285])
      (.split [5]
        (.leaf [25,30,35,40,45,190,285])
        (.split [7,19]
          (.leaf [21,28,35,49,152,190,266,285,342])
          (.split [3,7]
            (.split [5,7]
              (.leaf [21,28,30,35,45,266,285])
              (.leaf [21,28,30,36,45,48,54,266,285,342,456]))
            (.split [5,7]
              (.leaf [28,30,35,40,42,45,50,190,266,285,399])
              (.leaf [28,30,36,40,42,45,48,50,54,152,190,266,285,342,399])))))
  even :=
    .leaf [28,30,32,36,40,42,48,50,152,190,266,342]
  six :=
    .leaf [28,30,32,36,40,42,48,54,152,342]

set_option maxHeartbeats 60000000 in
theorem coarse19Check : coarse19.check 19 [12] [24] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
