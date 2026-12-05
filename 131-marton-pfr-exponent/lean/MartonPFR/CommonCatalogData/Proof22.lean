import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source110 : OrdinarySource := .rule 7 0 (.revcond ⟨#[103,15], #[103], 23, 0, #[[0]], []⟩ d1133 d1134 d1137 d1140)
theorem checked110 : source110.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source111 : OrdinarySource := .rule 7 0 (.revcond ⟨#[103,15], #[15], 23, 0, #[[1]], []⟩ d1133 d1141 d1137 d1144)
theorem checked111 : source111.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source112 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1030,518,262,198,38,22,14], #[1030,518,262,198,38,22], 7, 1030, #[[0],[1],[2],[3],[4],[5]], [0]⟩ d119 d125 d1147 d122)
theorem checked112 : source112.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source113 : OrdinarySource := .rule 11 0 (.revcond ⟨#[1030,518,262,198,38,22,14], #[22,14], 7, 22, #[[5],[6]], [5]⟩ d119 d1153 d1147 d1150)
theorem checked113 : source113.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source114 : OrdinarySource := .rule 24 0 (.revcond ⟨#[10485760,6291456,655360,393216,61455,3855,255], #[10485760,6291456,655360,393216,65280,255], 196623, 0, #[[0],[1],[2],[3],[4,5],[6]], []⟩ d1164 d1177 d1161 d1173)
theorem checked114 : source114.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
