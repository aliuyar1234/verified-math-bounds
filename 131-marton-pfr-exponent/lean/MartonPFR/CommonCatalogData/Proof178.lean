import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source890 : OrdinarySource := .rule 24 0 (.sub ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,6], #[8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[8388616,4194312,2097160,1048584,524296,262152,131080,65544,32776,16392,8200,4104,2056,1032,520,264,136,72,40,24,6], #[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20],[21]], #[[0,20],[1,20],[2,20],[3,20],[4,20],[5,20],[6,20],[7,20],[8,20],[9,20],[10,20],[11,20],[12,20],[13,20],[14,20],[15,20],[16,20],[17,20],[18,20],[19,20],[21]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[0,21],[0]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[0]]⟩ d8265 d7833 d8267 d1487)
theorem checked890 : source890.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source891 : OrdinarySource := .rule 7 0 (.cyclic d8271 d8274 d8277 d8279 d8280 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked891 : source891.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source892 : OrdinarySource := .rule 16 0 (.bridge ⟨#[61455], #[], #[], 65535, 4080, #[], #[], [0]⟩ d0 d8281 d4 d8282)
theorem checked892 : source892.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source893 : OrdinarySource := .rule 14 0 (.bridge ⟨#[9219,5123,3075,640,384], #[10240,6144,640,384], #[640,384], 3327, 252, #[[0,2],[1,2],[3],[4]], #[[3],[4]], [2]⟩ d8283 d8284 d8288 d8293)
theorem checked893 : source893.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source894 : OrdinarySource := .rule 23 0 (.sub ⟨#[8386559,2048], #[8388606,1], #[8388607], #[8386558,2048,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d8295 d8297 d8298 d8300)
theorem checked894 : source894.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
