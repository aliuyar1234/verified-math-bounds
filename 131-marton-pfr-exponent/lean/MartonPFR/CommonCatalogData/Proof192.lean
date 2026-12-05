import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source960 : OrdinarySource := .rule 8 0 (.revcond ⟨#[5,3], #[3], 249, 5, #[[1]], [0]⟩ d8823 d8827 d8828 d8824)
theorem checked960 : source960.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source961 : OrdinarySource := .rule 28 0 (.revcond ⟨#[65535], #[], 268374015, 65535, #[], [0]⟩ d8793 d8829 d8796 d8831)
theorem checked961 : source961.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source962 : OrdinarySource := .rule 13 0 (.revcond ⟨#[8,4,2,1], #[], 8191, 0, #[], []⟩ d8838 d7403 d8835 d7402)
theorem checked962 : source962.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source963 : OrdinarySource := .inverse (.mix 1 0 d7404 d7404 d8845 d8845 d8845)
theorem checked963 : source963.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source964 : OrdinarySource := .rule 19 0 (.bridge ⟨#[262146,131074,65538,32770,16386,8194,4098,34,18,10,6], #[34,18,10,6], #[262146,131074,65538,32770,16386,8194,4098,34,18,10,6], 3, 3, #[[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d8846 d8847 d8850 d8853)
theorem checked964 : source964.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
