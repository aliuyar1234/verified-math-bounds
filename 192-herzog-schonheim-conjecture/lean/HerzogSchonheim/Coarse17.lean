module

public import HerzogSchonheim.Coarse

/-! # The mixed divisibility bound at 17 -/

@[expose] public section
namespace HerzogSchonheim.Exponents.Table

def coarse17 : Cover where
  core := [8,9,10,14,15,21,25,35,49]
  gens := [21,25,27,28,30,32,35,36,40,45,48,49,136,153,170,238,255]
  odd :=
    .split [3]
      (.leaf [21,27,30,36,45,48,153,255,408])
      (.split [5,17]
        (.leaf [25,30,35,40,45,136,153,170,238,255,357])
        (.split [3,17]
          (.leaf [21,30,36,45,48,54,136,153,170,238,255])
          (.split [2,17]
            (.leaf [28,30,36,40,42,48,50,54,136,170,238,255,306,357])
            (.split [3,7]
              (.split [5,7]
                (.leaf [21,28,30,35,45,49,238,255])
                (.leaf [21,28,30,36,45,48,54,238,255,306,408]))
              (.split [5,7]
                (.leaf [28,30,35,40,42,45,50,170,238,255,357])
                (.leaf [28,30,36,40,42,45,48,50,54,170,238,255,306,357,408]))))))
  even :=
    .leaf [28,30,32,36,40,42,48,50,136,170,238,306]
  six :=
    .leaf [28,30,32,36,40,42,48,54,136,306]

set_option maxHeartbeats 60000000 in
theorem coarse17Check : coarse17.check 17 [12] [24] = true := by decide +kernel

end HerzogSchonheim.Exponents.Table
