import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source865 : OrdinarySource := .rule 23 0 (.sub ⟨#[4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,1025,513,257,129,65,33,17,9,5,3], #[4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,1026,514,258,130,66,34,18,10,6], #[4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[12],[13],[14],[15],[16],[17],[18],[19],[20]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[20],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], #[[],[],[],[],[],[],[],[],[],[],[],[11],[],[],[],[],[],[],[],[],[],[]]⟩ d8079 d8080 d8081 d5571)
theorem checked865 : source865.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source866 : OrdinarySource := .rule 32 0 (.cond ⟨#[2147483649,33554433,16777217,8388609,1048577,524288,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[2147483652,33554436,16777220,8388612,1048580,32772,8196,4100,2052,1028,516], 4, 0, #[[0,22],[1,22],[2,22],[3,22],[4,22],[9,22],[11,22],[12,22],[13,22],[14,22],[15,22]], []⟩ d8096 d8097)
theorem checked866 : source866.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source867 : OrdinarySource := .rule 7 0 (.cond ⟨#[92,60,3], #[96,3], 5, 0, #[[0,1],[2]], []⟩ d8098 d8103)
theorem checked867 : source867.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source868 : OrdinarySource := .rule 7 0 (.revcond ⟨#[126], #[], 1, 126, #[], [0]⟩ d8105 d8106 d8104 d8107)
theorem checked868 : source868.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source869 : OrdinarySource := .rule 7 0 (.revcond ⟨#[112,14], #[126], 1, 14, #[[0,1]], [1]⟩ d8110 d4206 d8109 d4205)
theorem checked869 : source869.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
