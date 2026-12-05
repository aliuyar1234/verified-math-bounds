import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source795 : OrdinarySource := .rule 5 0 (.revcond ⟨#[4,2,1], #[5,3], 24, 1, #[[0,2],[1,2]], [2]⟩ d7552 d7553 d7549 d7555)
theorem checked795 : source795.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source796 : OrdinarySource := .rule 5 0 (.revcond ⟨#[28], #[], 3, 28, #[], [0]⟩ d7559 d7560 d7556 d7561)
theorem checked796 : source796.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source797 : OrdinarySource := .rule 6 0 (.revcond ⟨#[16,8,7], #[23,15], 32, 7, #[[0,2],[1,2]], [2]⟩ d7565 d7566 d7564 d7569)
theorem checked797 : source797.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source798 : OrdinarySource := .rule 7 0 (.revcond ⟨#[32,16,15], #[47,31], 64, 15, #[[0,2],[1,2]], [2]⟩ d7574 d7575 d7573 d7577)
theorem checked798 : source798.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source799 : OrdinarySource := .rule 14 0 (.revcond ⟨#[15460,640,384,20,12], #[640,384,20,12], 131, 15460, #[[1],[2],[3],[4]], [0]⟩ d7586 d7587 d7583 d7590)
theorem checked799 : source799.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
