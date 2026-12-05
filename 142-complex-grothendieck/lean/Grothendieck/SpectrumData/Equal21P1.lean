import Grothendieck.CertificateRanges
import Grothendieck.SpectrumData.Banks21

namespace Grothendieck.Harmonic.Data

checked_interval columnEq21p1 304 304
  (fun e => energy21[e]?.getD 0 = bankColumn banks21_raw e)

end Grothendieck.Harmonic.Data
