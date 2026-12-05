import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source715 : OrdinarySource := .rule 9 0 (.revcond ⟨#[258,130,66,34,18,10,6], #[260,132,68,36,20,12], 3, 258, #[[0,6],[1,6],[2,6],[3,6],[4,6],[5,6]], [0]⟩ d1753 d6913 d1752 d6910)
theorem checked715 : source715.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source716 : OrdinarySource := .rule 9 0 (.revcond ⟨#[258,130,66,34,18,10,6], #[264,136,72,40,24], 3, 258, #[[0,5],[1,5],[2,5],[3,5],[4,5]], [0]⟩ d1753 d6918 d1752 d6915)
theorem checked716 : source716.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source717 : OrdinarySource := .rule 10 0 (.revcond ⟨#[262,198,54,8,1], #[263,199,63], 519, 0, #[[0,4],[1,4],[2,3,4]], []⟩ d6926 d6927 d6923 d6930)
theorem checked717 : source717.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source718 : OrdinarySource := .rule 10 0 (.revcond ⟨#[263,199,63], #[263,63], 519, 0, #[[0],[2]], []⟩ d6927 d6931 d6930 d6934)
theorem checked718 : source718.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source719 : OrdinarySource := .rule 6 0 (.revcond ⟨#[27,4], #[31], 35, 0, #[[0,1]], []⟩ d6942 d6943 d6939 d6946)
theorem checked719 : source719.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
