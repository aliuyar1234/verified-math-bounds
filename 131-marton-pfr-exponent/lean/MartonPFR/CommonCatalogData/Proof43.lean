import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source215 : OrdinarySource := .rule 32 0 (.cyclic d2330 d2333 d2344 d2353 d2356 #[[30],[0,1,30],[0,2,30],[0,3,30],[0,4,30],[0,5,30],[0,6,30],[0,7,30],[0,8,30],[0,9,30],[0,10,30],[0,11,30],[0,12,30],[0,13,30],[0,14,30],[0,15,30],[0,16,30],[0,17,30],[0,18,30],[0,19,30],[0,20,30],[0,21,30],[0,22,30],[0,23,30],[0,24,30],[0,25,30],[0,26,30],[0,27,30],[0,28,30],[0,29,30],[0,30]] #[[0,30],[1,30],[2,30],[3,30],[4,30],[5,30],[6,30],[7,30],[8,30],[9,30],[10,30],[11,30],[12,30],[13,30],[14,30],[15,30],[16,30],[17,30],[18,30],[19,30],[20,30],[21,30],[22,30],[23,30],[24,30],[25,30],[26,30],[27,30],[28,30],[29,30],[0]])
theorem checked215 : source215.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source216 : OrdinarySource := .rule 32 0 (.cyclic d2360 d2364 d2366 d2368 d2370 #[[29],[0,1,29],[0,2,29],[0,3,29],[0,4,29],[0,5,29],[0,6,29],[0,7,29],[8],[9],[10],[11],[12],[13],[14],[0,15,29],[0,16,29],[0,17,29],[0,18,29],[0,19,29],[0,20,29],[0,21,29],[0,29],[22],[23],[24],[25],[26],[27],[28]] #[[0,22],[1,22],[2,22],[3,22],[4,22],[5,22],[6,22],[7,22],[8],[9],[10],[11],[12],[13],[14],[15,22],[16,22],[17,22],[18,22],[19,22],[20,22],[21,22],[23],[24],[25],[26],[27],[28],[29],[0]])
theorem checked216 : source216.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source217 : OrdinarySource := .rule 8 0 (.cyclic d1281 d2374 d2375 d1276 d329 #[[1],[0,1]] #[[0,1],[0]])
theorem checked217 : source217.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source218 : OrdinarySource := .rule 8 0 (.cyclic d2379 d2382 d2385 d2386 d2387 #[[1],[0,1]] #[[0,1],[0]])
theorem checked218 : source218.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source219 : OrdinarySource := .rule 9 0 (.cyclic d2389 d2391 d2392 d856 d854 #[[0]] #[[0]])
theorem checked219 : source219.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
