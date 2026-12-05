import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source995 : OrdinarySource := .rule 24 0 (.revcond ⟨#[8388624,4194320,2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48,9,5,3], #[8388640,4194336,2097184,1048608,524320,262176,131104,65568,32800,16416,8224,4128,2080,1056,544,288,160,96,9,5,3], 17, 8388624, #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18],[19],[20],[21]], [0]⟩ d9080 d9088 d9091 d9085)
theorem checked995 : source995.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source996 : OrdinarySource := .rule 20 0 (.bridge ⟨#[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[], #[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048560, 524289, #[], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩ d9092 d6459 d9093 d6462)
theorem checked996 : source996.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source997 : OrdinarySource := .rule 8 0 (.bridge ⟨#[254,1], #[255], #[], 3, 2, #[[0,1]], #[], [1]⟩ d9094 d831 d9095 d9096)
theorem checked997 : source997.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source998 : OrdinarySource := .rule 17 0 (.sub ⟨#[78023,45255,28871,2048,1024,512,256,36,20,12], #[65536,32768,16384,12743,2304,1280,768,36,20,12], #[78279,45511,29127,2304,1280,768,36,20,12], #[65536,32768,16384,12487,2048,1024,512,256,36,20,12], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6],[7],[8],[9]], #[[0,3],[1,3],[2,3],[4],[5],[6],[7],[8],[9]], #[[],[0,1],[0,2],[0],[3],[4],[5],[6],[7],[8],[9]], #[[0],[0],[0],[0],[],[],[],[],[],[],[]]⟩ d9100 d9103 d9104 d9110)
theorem checked998 : source998.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source999 : OrdinarySource := .rule 13 0 (.sub ⟨#[5104,3056,2032,8,4,2,1], #[4096,2048,1024,1009,9,5,3], #[5105,3057,2033,9,5,3], #[4096,2048,1024,1008,8,4,2,1], #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], #[[0,3],[1,3],[2,3],[4],[5],[6]], #[[],[0,1],[0,2],[0],[3],[4],[5],[6]], #[[0],[0],[0],[0],[],[],[],[]]⟩ d9113 d9116 d9117 d9121)
theorem checked999 : source999.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
