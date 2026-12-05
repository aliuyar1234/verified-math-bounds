import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source75 : OrdinarySource := .rule 25 0 (.revcond ⟨#[16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2], #[16777218,8388610,4194306,2097154,1048578,524290,262146,131074,65538,32770,16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], 1, 2, #[[0,23],[1,23],[2,23],[3,23],[4,23],[5,23],[6,23],[7,23],[8,23],[9,23],[10,23],[11,23],[12,23],[13,23],[14,23],[15,23],[16,23],[17,23],[18,23],[19,23],[20,23],[21,23],[22,23]], [23]⟩ d658 d659 d657 d662)
theorem checked75 : source75.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source76 : OrdinarySource := .rule 5 0 (.revcond ⟨#[16,8,4,2], #[18,10,6], 1, 2, #[[0,3],[1,3],[2,3]], [3]⟩ d665 d666 d664 d669)
theorem checked76 : source76.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source77 : OrdinarySource := .rule 22 0 (.revcond ⟨#[2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256], #[2097408,1048832,524544,262400,131328,65792,33024,16640,8448,4352,2304,1280,768], 1, 256, #[[0,13],[1,13],[2,13],[3,13],[4,13],[5,13],[6,13],[7,13],[8,13],[9,13],[10,13],[11,13],[12,13]], [13]⟩ d681 d682 d680 d685)
theorem checked77 : source77.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source78 : OrdinarySource := .rule 16 0 (.revcond ⟨#[32768,16384,8192,6144,1024,512,256,192], #[32960,16576,8384,6336,1216,704,448], 1, 192, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], [7]⟩ d698 d699 d697 d702)
theorem checked78 : source78.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source79 : OrdinarySource := .rule 13 0 (.revcond ⟨#[4096,2048,1536,256,128,96], #[4192,2144,1632,352,224], 1, 96, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [5]⟩ d714 d715 d713 d718)
theorem checked79 : source79.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
