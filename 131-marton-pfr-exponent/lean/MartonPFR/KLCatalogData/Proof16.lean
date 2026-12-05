import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source80 : KLSource := .elementary (.bridge ⟨#[135,120], #[255], #[135], 15, 15, #[[0,1]], #[[0]], []⟩ d848 d849 d852 d856)
theorem checked80 : source80.check meanings = true := by decide +kernel

def source81 : KLSource := .elementary (.bridge ⟨#[3], #[3], #[], 1, 1, #[[0]], #[], []⟩ d857 d858 d861 d865)
theorem checked81 : source81.check meanings = true := by decide +kernel

def source82 : KLSource := .elementary (.bridge ⟨#[322,129,34,18,10,6], #[322,129,34,18,10,6], #[322,34,18,10,6], 3, 3, #[[0],[1],[2],[3],[4],[5]], #[[0],[2],[3],[4],[5]], []⟩ d866 d867 d870 d874)
theorem checked82 : source82.check meanings = true := by decide +kernel

def source83 : KLSource := .elementary (.bridge ⟨#[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[3221225472,536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[536870913,268435457,134217729,67108865,33554433,16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1073741825, 1073741825, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29]], []⟩ d875 d876 d879 d883)
theorem checked83 : source83.check meanings = true := by decide +kernel

def source84 : KLSource := .elementary (.bridge ⟨#[36,20,12,3], #[36,20,12,3], #[36,20,12], 5, 5, #[[0],[1],[2],[3]], #[[0],[1],[2]], []⟩ d884 d885 d888 d892)
theorem checked84 : source84.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
