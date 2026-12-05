import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source845 : OrdinarySource := .rule 6 0 (.revcond ⟨#[23,15], #[15], 39, 0, #[[1]], []⟩ d7566 d7907 d7569 d7909)
theorem checked845 : source845.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source846 : OrdinarySource := .rule 28 0 (.revcond ⟨#[268435453,2], #[268435455], 1, 0, #[[0,1]], []⟩ d7918 d5270 d7914 d7625)
theorem checked846 : source846.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source847 : OrdinarySource := .rule 6 0 (.revcond ⟨#[40,24,3], #[43,27], 36, 0, #[[0,2],[1,2]], []⟩ d7923 d7929 d7920 d7926)
theorem checked847 : source847.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source848 : OrdinarySource := .rule 23 0 (.revcond ⟨#[4194308,2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[5242880,3145728,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], 5, 0, #[[0,2],[1,2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20]], []⟩ d7930 d7940 d7943 d7937)
theorem checked848 : source848.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source849 : OrdinarySource := .rule 7 0 (.revcond ⟨#[49,9,5,3], #[9,5,3], 65, 0, #[[1],[2],[3]], []⟩ d1033 d7944 d1036 d7947)
theorem checked849 : source849.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
