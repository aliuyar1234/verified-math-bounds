import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source210 : OrdinarySource := .rule 8 0 (.cyclic d2265 d2269 d2272 d2274 d260 #[[3],[0,3],[1],[2]] #[[0,1],[2],[3],[0]])
theorem checked210 : source210.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source211 : OrdinarySource := .rule 5 0 (.cyclic d2279 d2283 d2287 d2288 d289 #[[0],[2],[1,2]] #[[0],[1,2],[1]])
theorem checked211 : source211.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source212 : OrdinarySource := .rule 12 0 (.cyclic d2291 d2295 d2299 d2300 d291 #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]] #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]])
theorem checked212 : source212.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source213 : OrdinarySource := .rule 12 0 (.cyclic d2305 d2308 d2312 d2313 d2314 #[[9],[0,1,9],[0,2,9],[0,3,9],[0,9],[4],[5],[6],[7],[8]] #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[8],[9],[0]])
theorem checked213 : source213.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source214 : OrdinarySource := .rule 12 0 (.cyclic d2318 d2322 d2325 d2326 d304 #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6]] #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7],[0]])
theorem checked214 : source214.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
