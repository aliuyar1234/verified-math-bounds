import DiffBases.Certificate.DiameterData

namespace DiffBases.Certificate

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem diameter00_checked : replay diameter00 diameter00Tree = true := by decide +kernel

theorem diameter01_checked : replay diameter01 diameter01Tree = true := by decide +kernel

theorem diameter02_checked : replay diameter02 diameter02Tree = true := by decide +kernel

theorem diameter03_checked : replay diameter03 diameter03Tree = true := by decide +kernel

theorem diameter04_checked : replay diameter04 diameter04Tree = true := by decide +kernel

theorem diameter05_checked : replay diameter05 diameter05Tree = true := by decide +kernel

theorem diameter06_checked : replay diameter06 diameter06Tree = true := by decide +kernel

theorem diameter07_checked : replay diameter07 diameter07Tree = true := by decide +kernel

theorem diameter08_checked : replay diameter08 diameter08Tree = true := by decide +kernel

end DiffBases.Certificate
