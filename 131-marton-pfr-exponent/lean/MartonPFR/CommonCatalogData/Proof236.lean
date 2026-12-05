import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1180 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4126,2078,1950,94,62], #[4160,2112,1984], 31, 4126, #[[0,3],[1,3],[2,3]], [0]⟩ d10333 d10339 d10342 d10336)
theorem checked1180 : source1180.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1181 : OrdinarySource := .rule 22 0 (.sub ⟨#[2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,5,3], #[2097160,1048584,524296,262152,131080,65544,32776,16392,8200,4104,2056,1032,520,264,136,72,40,24,5,3], #[2097168,1048592,524304,262160,131088,65552,32784,16400,8208,4112,2064,1040,528,272,144,80,48,5,3], #[2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17],[18],[19]], #[[0,17],[1,17],[2,17],[3,17],[4,17],[5,17],[6,17],[7,17],[8,17],[9,17],[10,17],[11,17],[12,17],[13,17],[14,17],[15,17],[16,17],[18],[19]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[0],[18],[19]], #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[],[]]⟩ d10343 d10345 d10347 d1466)
theorem checked1181 : source1181.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1182 : OrdinarySource := .rule 5 0 (.bridge ⟨#[16], #[], #[], 31, 15, #[], #[], [0]⟩ d7560 d10348 d7561 d10350)
theorem checked1182 : source1182.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1183 : OrdinarySource := .rule 8 0 (.bridge ⟨#[144,80,48], #[160,96], #[], 63, 15, #[[0,2],[1,2]], #[], [2]⟩ d10351 d10352 d10353 d10355)
theorem checked1183 : source1183.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1184 : OrdinarySource := .rule 4 0 (.add (.cond ⟨#[], #[], 15, 0, #[], []⟩ d4028 d4028) (.revcond ⟨#[8,4,2], #[], 1, 14, #[], [0, 1, 2]⟩ d617 d4028 d616 d4027))
theorem checked1184 : source1184.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
