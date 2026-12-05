import DiffBases.Certificate.DiameterData

namespace DiffBases.Certificate

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem diameter09_checked : replay diameter09 diameter09Tree = true := by decide +kernel

theorem diameter10_checked : replay diameter10 diameter10Tree = true := by decide +kernel

theorem diameter11_checked : replay diameter11 diameter11Tree = true := by decide +kernel

theorem diameter12_checked : replay diameter12 diameter12Tree = true := by decide +kernel

theorem diameter13_checked : replay diameter13 diameter13Tree = true := by decide +kernel

theorem diameter14_checked : replay diameter14 diameter14Tree = true := by decide +kernel

theorem diameter15_checked : replay diameter15 diameter15Tree = true := by decide +kernel

theorem diameter16_checked : replay diameter16 diameter16Tree = true := by decide +kernel

theorem diameter17_checked : replay diameter17 diameter17Tree = true := by decide +kernel

theorem diameter18_checked : replay diameter18 diameter18Tree = true := by decide +kernel

theorem diameter19_checked : replay diameter19 diameter19Tree = true := by decide +kernel

end DiffBases.Certificate
