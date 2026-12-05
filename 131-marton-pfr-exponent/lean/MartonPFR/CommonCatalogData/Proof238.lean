import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1190 : OrdinarySource := .rule 7 0 (.cond ⟨#[95,63], #[63], 79, 95, #[[1]], [0]⟩ d10390 d10391)
theorem checked1190 : source1190.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1191 : OrdinarySource := .rule 14 0 (.revcond ⟨#[9456,5360,3312,640,384], #[10240,6144,640,384], 15, 3312, #[[0,2],[1,2],[3],[4]], [2]⟩ d10398 d8283 d10395 d8288)
theorem checked1191 : source1191.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1192 : OrdinarySource := .rule 22 0 (.revcond ⟨#[1835008,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[1835009,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 2097152, 1, #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18]], [18]⟩ d10411 d10376 d10408 d10414)
theorem checked1192 : source1192.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1193 : OrdinarySource := .rule 22 0 (.sub ⟨#[2097159,1048583,524295,262151,131079,65543,32775,16391,8199,4103,2055,1031,519,263,135,71,39,23], #[2097160,1048584,524296,262152,131080,65544,32776,16392,8200,4104,2056,1032,520,264,136,72,40,24], #[2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48], #[2097159,1048583,524295,262151,131079,65543,32775,16391,8199,4103,2055,1031,519,263,135,71,39,23,15], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[0]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0]]⟩ d10415 d5624 d10346 d10416)
theorem checked1193 : source1193.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1194 : OrdinarySource := .rule 12 0 (.bridge ⟨#[2050,1026,514,258,130,66,34,18,10,6], #[12], #[2050,1026,514,258,130,66,34,18,10,6], 5, 3, #[[8,9]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], [9]⟩ d10417 d1264 d10419 d1267)
theorem checked1194 : source1194.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
