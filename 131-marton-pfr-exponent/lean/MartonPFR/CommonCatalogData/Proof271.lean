import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source1355 : OrdinarySource := .rule 14 0 (.revcond ⟨#[16257,125], #[16257], 2, 125, #[[0]], [1]⟩ d11638 d8691 d11637 d8694)
theorem checked1355 : source1355.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1356 : OrdinarySource := .rule 18 0 (.revcond ⟨#[131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,36,20,12], #[131136,65600,32832,16448,8256,4160,2112,1088,576,320,192,36,20,12], 7, 64, #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12],[13],[14]], [11]⟩ d11652 d11653 d11649 d11656)
theorem checked1356 : source1356.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1357 : OrdinarySource := .rule 18 0 (.revcond ⟨#[36864,20480,12288,2049,1025,513,257,129,65,33,17,9,5,3], #[36864,20480,12288,2304,1280,768,129,65,33,17,9,5,3], 200705, 257, #[[0],[1],[2],[3,6],[4,6],[5,6],[7],[8],[9],[10],[11],[12],[13]], [6]⟩ d11657 d11669 d11673 d11665)
theorem checked1357 : source1357.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1358 : OrdinarySource := .rule 13 0 (.cond ⟨#[8065,126], #[8191], 1, 0, #[[0,1]], []⟩ d11683 d9402)
theorem checked1358 : source1358.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source1359 : OrdinarySource := .rule 9 0 (.revcond ⟨#[1], #[], 510, 1, #[], [0]⟩ d11687 d6862 d11684 d6865)
theorem checked1359 : source1359.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
