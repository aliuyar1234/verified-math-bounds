import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source830 : OrdinarySource := .rule 9 0 (.cyclic d7040 d2391 d7822 d7037 d7035 #[[0]] #[[0]])
theorem checked830 : source830.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source831 : OrdinarySource := .rule 18 0 (.sub ⟨#[260323,1028,516,260,20,12], #[245760,14823,1280,768,20,12], #[260583,1280,768,20,12], #[245760,14563,1028,516,260,20,12], #[[0,3],[1,3],[2,3],[4],[5]], #[[0,1],[2],[3],[4],[5]], #[[],[0],[1],[2],[3],[4],[5]], #[[0],[0],[],[],[],[],[]]⟩ d7825 d7827 d7828 d7831)
theorem checked831 : source831.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source832 : OrdinarySource := .rule 24 0 (.sub ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,1025,513,257,129,65,33,17,9,5,3], #[8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,1026,514,258,130,66,34,18,10,6], #[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,21],[1,21],[2,21],[3,21],[4,21],[5,21],[6,21],[7,21],[8,21],[9,21],[10,21],[11,21],[12,21],[13,21],[14,21],[15,21],[16,21],[17,21],[18,21],[19,21],[20,21]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[13],[14],[15],[16],[17],[18],[19],[20],[21]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[21],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21]], #[[],[],[],[],[],[],[],[],[],[],[],[],[12],[],[],[],[],[],[],[],[],[],[]]⟩ d7832 d7833 d7834 d1487)
theorem checked832 : source832.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source833 : OrdinarySource := .rule 18 0 (.cond ⟨#[1028,516,260,20,12], #[1280,768,20,12], 260583, 0, #[[0,2],[1,2],[3],[4]], []⟩ d7838 d7839)
theorem checked833 : source833.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source834 : OrdinarySource := .rule 7 0 (.cond ⟨#[115,10,6], #[121], 1, 121, #[[0,1]], [0, 1]⟩ d5869 d7845)
theorem checked834 : source834.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
