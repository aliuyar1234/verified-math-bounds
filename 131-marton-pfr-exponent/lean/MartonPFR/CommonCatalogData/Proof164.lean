import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source820 : OrdinarySource := .rule 10 0 (.sub ⟨#[527,271,207], #[560,304,240], #[704,448], #[527,271,207,63], #[[0,2],[1,2]], #[[0,2],[1,2]], #[[0],[1],[2],[0]], #[[],[],[],[0]]⟩ d7725 d6966 d7726 d7727)
theorem checked820 : source820.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source821 : OrdinarySource := .rule 16 0 (.sub ⟨#[65532,3], #[65523,12], #[65535], #[65520,12,3], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5153 d7730 d3 d7732)
theorem checked821 : source821.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source822 : OrdinarySource := .rule 16 0 (.sub ⟨#[65534,1], #[65533,2], #[65535], #[65532,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d7091 d6720 d3 d6721)
theorem checked822 : source822.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source823 : OrdinarySource := .rule 12 0 (.sub ⟨#[768,128,64,32,16,8,4,2,1], #[3073,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], #[3072,768,128,64,32,16,8,4,2,1], #[[0,8],[1,8],[2,8],[3,8],[4,8],[5,8],[6,8],[7,8]], #[[1],[2],[3],[4],[5],[6],[7],[8]], #[[8],[0],[1],[2],[3],[4],[5],[6],[7],[8]], #[[0],[],[],[],[],[],[],[],[],[]]⟩ d7735 d7736 d7737 d400)
theorem checked823 : source823.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source824 : OrdinarySource := .rule 14 0 (.sub ⟨#[8193,4097,2049,1025,513,257,129,65,33,17,9,5], #[8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[8196,4100,2052,1028,516,260,132,68,36,20,12], #[8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[0]], #[[],[],[],[],[],[],[],[],[],[],[],[],[0]]⟩ d756 d742 d755 d743)
theorem checked824 : source824.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
