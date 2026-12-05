import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source720 : OrdinarySource := .rule 10 0 (.revcond ⟨#[271,143,79,47,31], #[384,79,47,31], 527, 0, #[[0,1],[2],[3],[4]], []⟩ d6826 d6955 d6829 d6952)
theorem checked720 : source720.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source721 : OrdinarySource := .rule 5 0 (.revcond ⟨#[28,2], #[30], 7, 0, #[[0,1]], []⟩ d6962 d5052 d6959 d5054)
theorem checked721 : source721.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source722 : OrdinarySource := .rule 10 0 (.revcond ⟨#[304,240,8,4,2,1], #[305,241,9,5,3], 561, 0, #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d6972 d6973 d6969 d6976)
theorem checked722 : source722.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source723 : OrdinarySource := .rule 10 0 (.revcond ⟨#[305,241,9,5,3], #[312,248], 561, 9, #[[0,2],[1,2]], [2]⟩ d6973 d6977 d6976 d6980)
theorem checked723 : source723.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source724 : OrdinarySource := .rule 16 0 (.revcond ⟨#[31], #[], 65507, 0, #[], []⟩ d6788 d6981 d6790 d6983)
theorem checked724 : source724.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
