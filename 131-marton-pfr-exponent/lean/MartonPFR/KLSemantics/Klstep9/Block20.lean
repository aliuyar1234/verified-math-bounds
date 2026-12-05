import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry189 : CheckedKLRow := ⟨189, 1, (.bridge ⟨#[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1572864,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 524289, 524289, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d783 d1750 d1755 d1760)⟩
theorem checked189 : entry189.valid table rows columns.size = true := by decide +kernel

def entry190 : CheckedKLRow := ⟨190, 1, (.bridge ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], 32769, 32769, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[1],[2],[3],[4],[5],[6,7],[8],[9],[10],[11],[12],[13]], []⟩ d1761 d1770 d1767 d1773)⟩
theorem checked190 : entry190.valid table rows columns.size = true := by decide +kernel

def entry191 : CheckedKLRow := ⟨191, 1, (.bridge ⟨#[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 262145, 262145, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], []⟩ d1774 d1775 d1777 d1778)⟩
theorem checked191 : entry191.valid table rows columns.size = true := by decide +kernel

def entry192 : CheckedKLRow := ⟨192, 1, (.bridge ⟨#[192,53,12,3], #[192,53,12,3], #[192,53,3], 833, 833, #[[0],[1],[2],[3]], #[[0],[1],[3]], []⟩ d1470 d1779 d1783 d1787)⟩
theorem checked192 : entry192.valid table rows columns.size = true := by decide +kernel

def entry193 : CheckedKLRow := ⟨193, 1, (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[5],[6],[7]], []⟩ d1788 d1789 d1792 d1797)⟩
theorem checked193 : entry193.valid table rows columns.size = true := by decide +kernel

def entry194 : CheckedKLRow := ⟨194, 1, (.bridge ⟨#[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,96,19,11,7], #[2051,1027,515,387,19,11,7], 35, 35, #[[0],[1],[2],[3],[4],[5],[6],[7]], #[[0],[1],[2],[3],[5],[6],[7]], []⟩ d1788 d1798 d1800 d1797)⟩
theorem checked194 : entry194.valid table rows columns.size = true := by decide +kernel

def entry195 : CheckedKLRow := ⟨195, 1, (.bridge ⟨#[24576,8191], #[24576,8191], #[32767], 4095, 28671, #[[0],[1]], #[[0,1]], [0]⟩ d1808 d1814 d1811 d1815)⟩
theorem checked195 : entry195.valid table rows columns.size = true := by decide +kernel

def entry196 : CheckedKLRow := ⟨196, 1, (.bridge ⟨#[29,2], #[29,2], #[31], 1, 1, #[[0],[1]], #[[0,1]], []⟩ d1826 d1315 d1323 d1822)⟩
theorem checked196 : entry196.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
