import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source140 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[8704,4608,2560,1536,258,130,66,34,18,10,6], 3, 0, #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[8],[9],[10],[11]], []⟩ d741 d1388 d744 d1385)
theorem checked140 : source140.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source141 : OrdinarySource := .rule 24 0 (.revcond ⟨#[8388608,4194304,2097152,1110016,1044480,2048,1024,512,271,255], #[9498624,5304320,3207168,1044480,2319,1295,783,255], 61455, 0, #[[0,3],[1,3],[2,3],[4],[5,8],[6,8],[7,8],[9]], []⟩ d1405 d1406 d1401 d1411)
theorem checked141 : source141.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source142 : OrdinarySource := .rule 27 0 (.revcond ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8650752,4456448,2359296,1310720,786432,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 117440513, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], []⟩ d555 d564 d1414 d561)
theorem checked142 : source142.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source143 : OrdinarySource := .rule 14 0 (.revcond ⟨#[8703,4607,3584], #[12288,3584], 1023, 4607, #[[0,1],[2]], [1]⟩ d575 d1415 d1419 d1421)
theorem checked143 : source143.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source144 : OrdinarySource := .rule 10 0 (.revcond ⟨#[960,32,23,8], #[992,31], 103, 0, #[[0,1],[2,3]], []⟩ d1433 d1434 d1429 d1438)
theorem checked144 : source144.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
