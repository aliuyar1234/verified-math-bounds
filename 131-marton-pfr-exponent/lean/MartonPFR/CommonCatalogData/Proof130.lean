import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source650 : OrdinarySource := .rule 7 0 (.cyclic d6435 d6438 d6441 d6443 d5026 #[[2],[0,2],[1]] #[[0,1],[2],[0]])
theorem checked650 : source650.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source651 : OrdinarySource := .rule 10 0 (.bridge ⟨#[3], #[], #[3], 1022, 1021, #[], #[[0]], [0]⟩ d6444 d6445 d6446 d6448)
theorem checked651 : source651.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source652 : OrdinarySource := .rule 16 0 (.bridge ⟨#[65503], #[], #[], 65535, 32, #[], #[], [0]⟩ d0 d965 d4 d6451)
theorem checked652 : source652.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source653 : OrdinarySource := .rule 34 0 (.bridge ⟨#[8589934593,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[], #[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 8590958046, 524289, #[], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18]⟩ d6452 d6453 d6455 d6458)
theorem checked653 : source653.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source654 : OrdinarySource := .rule 20 0 (.bridge ⟨#[262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[], 524289, 524288, #[[0,18],[1,18],[2,18],[3,18],[4,18],[5,18],[6,18],[7,18],[8,18],[9,18],[10,18],[11,18],[12,18],[13,18],[14,18],[15,18],[16,18],[17,18]], #[], [18]⟩ d6459 d6460 d6462 d6466)
theorem checked654 : source654.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
