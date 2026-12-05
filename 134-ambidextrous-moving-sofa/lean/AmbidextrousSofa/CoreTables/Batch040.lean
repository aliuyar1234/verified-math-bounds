import AmbidextrousSofa.CoreSource

namespace AmbidextrousSofa.Radix.CoreCatalog0320

def entries : List CoreSource := [
  ⟨20074,.cell 8 35 ⟨522808,544533⟩⟩,
  ⟨20075,.cell 9 32 ⟨511843,533269⟩⟩,
  ⟨20076,.cell 9 34 ⟨511843,533269⟩⟩,
  ⟨20077,.cell 10 31 ⟨507510,528976⟩⟩,
  ⟨20078,.cell 10 33 ⟨507510,528976⟩⟩,
  ⟨20079,.cell 11 29 ⟨493851,515116⟩⟩,
  ⟨20080,.cell 12 30 ⟨492039,513298⟩⟩,
  ⟨20081,.cell 13 27 ⟨478098,499585⟩⟩,
  ⟨20082,.cell 13 28 ⟨478098,499585⟩⟩,
  ⟨20083,.cell 13 29 ⟨478098,499585⟩⟩,
  ⟨20084,.cell 14 26 ⟨473739,495262⟩⟩,
  ⟨20085,.cell 14 28 ⟨473739,495262⟩⟩,
  ⟨20086,.cell 15 25 ⟨462347,484170⟩⟩,
  ⟨20087,.cell 16 24 ⟨457332,479254⟩⟩,
  ⟨20088,.cell 17 22 ⟨445195,466791⟩⟩,
  ⟨20089,.cell 17 23 ⟨445195,466791⟩⟩,
  ⟨20090,.cell 18 22 ⟨440940,462093⟩⟩,
  ⟨20091,.cell 19 20 ⟨431810,452253⟩⟩,
  ⟨20092,.cell 19 21 ⟨431810,452253⟩⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem valid : entries.all CoreSource.check=true := by decide +kernel

end AmbidextrousSofa.Radix.CoreCatalog0320
