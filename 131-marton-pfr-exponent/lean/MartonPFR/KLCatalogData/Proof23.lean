import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source115 : KLSource := .elementary (.bridge ⟨#[112,12,2,1], #[112,12,2,1], #[113,12,3], 20, 20, #[[0],[1],[2],[3]], #[[0,3],[1],[2,3]], []⟩ d1390 d1391 d1395 d1387)
theorem checked115 : source115.check meanings = true := by decide +kernel

def source116 : KLSource := .elementary (.bridge ⟨#[12288,3073,769,129,65,33,17,9,5,3], #[12288,3073,769,129,65,33,17,9,5,3], #[12288,769,129,65,33,17,9,5,3], 4097, 4097, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d1396 d1397 d1401 d1405)
theorem checked116 : source116.check meanings = true := by decide +kernel

def source117 : KLSource := .elementary (.bridge ⟨#[131,67,11,7], #[131,67,11,7], #[132,68,12], 51, 112, #[[0],[1],[2],[3]], #[[0,3],[1,3],[2,3]], [1]⟩ d1406 d1412 d1409 d1415)
theorem checked117 : source117.check meanings = true := by decide +kernel

def source118 : KLSource := .elementary (.bridge ⟨#[131073,65537,32769,16385,8193,4097,2049,1025,768,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1025,768,129,65,33,17,9,5,3], #[131073,65537,32769,16385,8193,4097,2049,1025,129,65,33,17,9,5,3], 257, 257, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15]], #[[0],[1],[2],[3],[4],[5],[6],[7],[9],[10],[11],[12],[13],[14],[15]], []⟩ d1416 d1417 d1420 d1424)
theorem checked118 : source118.check meanings = true := by decide +kernel

def source119 : KLSource := .elementary (.bridge ⟨#[138752,130560,271,255], #[138752,130560,271,255], #[139023,130560,255], 15, 138767, #[[0],[1],[2],[3]], #[[0,2],[1],[3]], [0]⟩ d1435 d1442 d1439 d1443)
theorem checked119 : source119.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
