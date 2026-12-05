import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source590 : OrdinarySource := .rule 9 0 (.sub ⟨#[510,1], #[509,2], #[511], #[508,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5745 d5747 d5443 d5749)
theorem checked590 : source590.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source591 : OrdinarySource := .rule 16 0 (.sub ⟨#[51072,10112,6016,3968,64,32,16,15], #[49167,8192,4096,2048,1920,79,47,31], #[51087,10112,6016,3968,79,47,31], #[49152,8192,4096,2048,1920,64,32,16,15], #[[0,7],[1],[2],[3],[4,7],[5,7],[6,7]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7]], #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6],[7]], #[[0],[0],[0],[0],[0],[],[],[],[]]⟩ d5754 d5759 d5760 d5765)
theorem checked591 : source591.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source592 : OrdinarySource := .rule 10 0 (.sub ⟨#[512,256,128,64,35,19,11,7], #[515,259,131,67,32,16,8,4], #[519,263,135,71,36,20,12], #[512,256,128,64,32,16,8,4,3], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], #[[0],[1],[2],[3],[0,4],[0,5],[0,6],[0,7],[0]], #[[],[],[],[],[0],[0],[0],[0],[0]]⟩ d5769 d5772 d5773 d5776)
theorem checked592 : source592.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source593 : OrdinarySource := .rule 16 0 (.sub ⟨#[65528,7], #[65527,8], #[65535], #[65520,8,7], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d12 d5778 d3 d5781)
theorem checked593 : source593.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source594 : OrdinarySource := .rule 10 0 (.sub ⟨#[800,160,96,16,8,4,2,1], #[769,128,64,32,17,9,5,3], #[801,160,96,17,9,5,3], #[768,128,64,32,16,8,4,2,1], #[[0,7],[1],[2],[3,7],[4,7],[5,7],[6,7]], #[[0,3],[1,3],[2,3],[4],[5],[6],[7]], #[[7],[0,1,7],[0,2,7],[0,7],[3],[4],[5],[6],[7]], #[[0],[0],[0],[0],[],[],[],[],[]]⟩ d5784 d5787 d5788 d5791)
theorem checked594 : source594.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
