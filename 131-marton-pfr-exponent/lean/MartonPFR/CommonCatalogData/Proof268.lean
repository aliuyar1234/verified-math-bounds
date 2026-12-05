import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1340 : OrdinarySource := .rule 5 0 (.cond ⟨#[17,14], #[31], 1, 0, #[[0,1]], []⟩ d11555 d409)
theorem checked1340 : source1340.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1341 : OrdinarySource := .rule 20 0 (.cond ⟨#[524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,144,80,48,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,160,96,9,5,3], 17, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12,14],[13,14],[15],[16],[17]], []⟩ d11556 d11565)
theorem checked1341 : source1341.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1342 : OrdinarySource := .rule 24 0 (.cond ⟨#[8388864,4194560,2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768,129,65,33,17,9,5,3], #[8388864,4194560,2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768,144,80,48,9,5,3], 257, 0, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15,18],[16,18],[17,18],[19],[20],[21]], []⟩ d10629 d11574)
theorem checked1342 : source1342.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1343 : OrdinarySource := .rule 20 0 (.revcond ⟨#[240,15], #[255], 1048320, 15, #[[0,1]], [1]⟩ d11582 d11583 d11579 d11586)
theorem checked1343 : source1343.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1344 : OrdinarySource := .rule 13 0 (.revcond ⟨#[2049,1537,257,129,65,33,17,9,5,3], #[2049,257,129,65,33,17,9,5,3], 4097, 0, #[[0],[2],[3],[4],[5],[6],[7],[8],[9]], []⟩ d10421 d10422 d10436 d11587)
theorem checked1344 : source1344.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
