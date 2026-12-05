import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1165 : OrdinarySource := .rule 8 0 (.sub ⟨#[128,64,57], #[185,121,3], #[185,121], #[128,64,57,3], #[[0,2],[1,2]], #[[0],[1]], #[[0],[1],[2],[]], #[[],[],[],[2]]⟩ d10230 d10231 d10232 d10235)
theorem checked1165 : source1165.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1166 : OrdinarySource := .rule 8 0 (.sub ⟨#[185,121,5,3], #[128,64,57,3], #[185,121,3], #[128,64,57,5,3], #[[0],[1],[3]], #[[0,2],[1,2],[3]], #[[],[0,1],[0],[2],[3]], #[[0],[0],[0],[],[]]⟩ d10053 d10235 d10231 d10048)
theorem checked1166 : source1166.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1167 : OrdinarySource := .rule 12 0 (.sub ⟨#[2063,1039,527,271,143,79,47,31], #[1032,520,264,136,72,40,24,7], #[1039,527,271,143,79,47,31], #[2056,1032,520,264,136,72,40,24,7], #[[1],[2],[3],[4],[5],[6],[7]], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], #[[0,1],[],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[1]], #[[0],[0],[0],[0],[0],[0],[0],[0],[0]]⟩ d7889 d10237 d7888 d10238)
theorem checked1167 : source1167.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1168 : OrdinarySource := .rule 10 0 (.sub ⟨#[515,259,131,67,47,31], #[524,268,140,76,32,16], #[540,284,156,92,48], #[515,259,131,67,32,16,15], #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[[0],[1],[2],[3],[0,4],[0,5],[0]], #[[],[],[],[],[0],[0],[0]]⟩ d10239 d10241 d10242 d10245)
theorem checked1168 : source1168.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1169 : OrdinarySource := .rule 8 0 (.sub ⟨#[64,57,3], #[133,121,3], #[121,3], #[133,64,57,3], #[[0,1],[2]], #[[1],[2]], #[[],[0],[1],[2]], #[[0],[],[],[]]⟩ d10234 d10246 d10247 d10249)
theorem checked1169 : source1169.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
