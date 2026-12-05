import Grothendieck.CertificateRanges
import Grothendieck.SpectrumData.Banks25

namespace Grothendieck.Harmonic.Data

checked_interval columnEq25p1 304 304
  (fun e => energy25[e]?.getD 0 = bankColumn banks25_raw e)

end Grothendieck.Harmonic.Data
