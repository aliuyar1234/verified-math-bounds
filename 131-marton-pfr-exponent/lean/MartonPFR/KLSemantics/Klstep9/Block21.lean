import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry197 : CheckedKLRow := ⟨197, 1, (.bridge ⟨#[3072,1023], #[3072,1023], #[4095], 255, 3327, #[[0],[1]], #[[0,1]], [0]⟩ d798 d1832 d1829 d1833)⟩
theorem checked197 : entry197.valid table rows columns.size = true := by decide +kernel

def entry198 : CheckedKLRow := ⟨198, 1, (.bridge ⟨#[3072,769,129,65,33,17,9,5,3], #[3072,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 1025, 1025, #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d1834 d1835 d1838 d1841)⟩
theorem checked198 : entry198.valid table rows columns.size = true := by decide +kernel

def entry199 : CheckedKLRow := ⟨199, 1, (.bridge ⟨#[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,384,65,33,17,9,5,3], #[32769,16385,8193,4097,2049,1025,513,65,33,17,9,5,3], 129, 129, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13]], #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12],[13]], []⟩ d1842 d1843 d1845 d1846)⟩
theorem checked199 : entry199.valid table rows columns.size = true := by decide +kernel

def entry200 : CheckedKLRow := ⟨200, 1, (.bridge ⟨#[48,9,7], #[48,9,7], #[55,9], 17, 17, #[[0],[1],[2]], #[[0,2],[1]], []⟩ d1847 d1848 d1853 d1858)⟩
theorem checked200 : entry200.valid table rows columns.size = true := by decide +kernel

def entry201 : CheckedKLRow := ⟨201, 1, (.bridge ⟨#[512,256,128,64,44,28], #[512,256,128,64,44,28], #[540,284,156,92,48], 19, 19, #[[0],[1],[2],[3],[4],[5]], #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d884 d885 d1861 d881)⟩
theorem checked201 : entry201.valid table rows columns.size = true := by decide +kernel

def entry202 : CheckedKLRow := ⟨202, 1, (.bridge ⟨#[65472,63], #[65472,63], #[65535], 1, 1, #[[0],[1]], #[[0,1]], []⟩ d1871 d1405 d1408 d1868)⟩
theorem checked202 : entry202.valid table rows columns.size = true := by decide +kernel

def entry203 : CheckedKLRow := ⟨203, 1, (.bridge ⟨#[8193,2049,513,257,129,65,33,17,9,5,3], #[8193,2049,513,257,129,65,33,17,9,5,3], #[65,33,17,9,5,3], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[5],[6],[7],[8],[9],[10]], []⟩ d1872 d1873 d1884 d1900)⟩
theorem checked203 : entry203.valid table rows columns.size = true := by decide +kernel

def entry204 : CheckedKLRow := ⟨204, 1, (.bridge ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 64, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d930 d937 d934 d927)⟩
theorem checked204 : entry204.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
