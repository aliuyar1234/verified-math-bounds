import MartonPFR.KLSemantics.Klstep9.Data

open Convexity

namespace MartonPFR.Certificate.Klstep9.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry145 : CheckedKLRow := ⟨145, 1, (.bridge ⟨#[96,25,5,3], #[96,25,5,3], #[25,5,3], 33, 33, #[[0],[1],[2],[3]], #[[1],[2],[3]], []⟩ d1461 d1462 d1465 d1468)⟩
theorem checked145 : entry145.valid table rows columns.size = true := by decide +kernel

def entry146 : CheckedKLRow := ⟨146, 1, (.positive d1469)⟩
theorem checked146 : entry146.valid table rows columns.size = true := by decide +kernel

def entry147 : CheckedKLRow := ⟨147, 1, (.positive d1470)⟩
theorem checked147 : entry147.valid table rows columns.size = true := by decide +kernel

def entry148 : CheckedKLRow := ⟨148, 1, (.positive d1471)⟩
theorem checked148 : entry148.valid table rows columns.size = true := by decide +kernel

def entry177 : CheckedKLRow := ⟨177, 1, (.bridge ⟨#[16760892,15423,1023], #[16760892,15423,1023], #[], 1, 1, #[[0],[1],[2]], #[], []⟩ d364 d1472 d1474 d369)⟩
theorem checked177 : entry177.valid table rows columns.size = true := by decide +kernel

def entry178 : CheckedKLRow := ⟨178, 1, (.bridge ⟨#[503,15], #[503,15], #[], 7, 8, #[[0],[1]], #[], [1]⟩ d250 d1475 d1477 d1478)⟩
theorem checked178 : entry178.valid table rows columns.size = true := by decide +kernel

def entry179 : CheckedKLRow := ⟨179, 1, (.bridge ⟨#[507,6], #[507,6], #[], 1, 1, #[[0],[1]], #[], []⟩ d63 d1479 d1480 d68)⟩
theorem checked179 : entry179.valid table rows columns.size = true := by decide +kernel

def entry180 : CheckedKLRow := ⟨180, 1, (.shannon ⟨#[4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,3073,513,257,129,65,33,17,9,5,3], #[4197376,2100224,1051648,527360,265216,134144,68608,35840,19456,11264,7168,512,256,128,64,32,16,8,4,2,1], #[4197377,2100225,1051649,527361,265217,134145,68609,35841,19457,11265,7169,513,257,129,65,33,17,9,5,3], #[4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,3072,512,256,128,64,32,16,8,4,2,1], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[0],[0,11,12],[0,11,13],[0,11,14],[0,11,15],[0,11,16],[0,11,17],[0,11,18],[0,11,19],[0,11,20],[0,11]], #[[],[],[],[],[],[],[],[],[],[],[],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0],[0]]⟩ d1503 d1516 d1517 d1532)⟩
theorem checked180 : entry180.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep9.Semantic
