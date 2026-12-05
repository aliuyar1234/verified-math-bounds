import DiffBases.Certificate.DiameterData
import DiffBases.ReplayDomain

namespace DiffBases.Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem diameter00_domain : rootDomain diameter00 diameter00Tree = true := by decide +kernel
theorem diameter01_domain : rootDomain diameter01 diameter01Tree = true := by decide +kernel
theorem diameter02_domain : rootDomain diameter02 diameter02Tree = true := by decide +kernel
theorem diameter03_domain : rootDomain diameter03 diameter03Tree = true := by decide +kernel
theorem diameter04_domain : rootDomain diameter04 diameter04Tree = true := by decide +kernel
theorem diameter05_domain : rootDomain diameter05 diameter05Tree = true := by decide +kernel
theorem diameter06_domain : rootDomain diameter06 diameter06Tree = true := by decide +kernel
theorem diameter07_domain : rootDomain diameter07 diameter07Tree = true := by decide +kernel
theorem diameter08_domain : rootDomain diameter08 diameter08Tree = true := by decide +kernel
theorem diameter09_domain : rootDomain diameter09 diameter09Tree = true := by decide +kernel
theorem diameter10_domain : rootDomain diameter10 diameter10Tree = true := by decide +kernel
theorem diameter11_domain : rootDomain diameter11 diameter11Tree = true := by decide +kernel
theorem diameter12_domain : rootDomain diameter12 diameter12Tree = true := by decide +kernel
theorem diameter13_domain : rootDomain diameter13 diameter13Tree = true := by decide +kernel
theorem diameter14_domain : rootDomain diameter14 diameter14Tree = true := by decide +kernel
theorem diameter15_domain : rootDomain diameter15 diameter15Tree = true := by decide +kernel

end DiffBases.Certificate
