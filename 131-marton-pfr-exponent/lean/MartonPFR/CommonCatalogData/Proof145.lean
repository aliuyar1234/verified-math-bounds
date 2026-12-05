import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source725 : OrdinarySource := .rule 10 0 (.revcond ⟨#[313,249,5,3], #[313,5,3], 569, 0, #[[0],[2],[3]], []⟩ d6836 d6984 d6839 d6987)
theorem checked725 : source725.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source726 : OrdinarySource := .rule 7 0 (.revcond ⟨#[33,25,5,2], #[33,25,7], 65, 0, #[[0],[1],[2,3]], []⟩ d6995 d6996 d6992 d6998)
theorem checked726 : source726.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source727 : OrdinarySource := .rule 7 0 (.revcond ⟨#[33,25,7], #[25,7], 65, 0, #[[1],[2]], []⟩ d6996 d6999 d6998 d7001)
theorem checked727 : source727.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source728 : OrdinarySource := .rule 7 0 (.revcond ⟨#[33,25,7], #[33,25], 65, 0, #[[0],[1]], []⟩ d6996 d7002 d6998 d7005)
theorem checked728 : source728.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source729 : OrdinarySource := .rule 32 0 (.revcond ⟨#[4027514880,252641280,16711680,61440,3840,240,8,4,2,1], #[4027514880,252641280,16711680,61455,3855,255], 983055, 0, #[[0],[1],[2],[3,6,7,8,9],[4,6,7,8,9],[5,6,7,8,9]], []⟩ d7019 d6282 d7017 d6041)
theorem checked729 : source729.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
