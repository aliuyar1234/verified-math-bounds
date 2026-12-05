import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source690 : OrdinarySource := .rule 10 0 (.cond ⟨#[897,125], #[125], 1, 0, #[[1]], []⟩ d6756 d6757)
theorem checked690 : source690.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source691 : OrdinarySource := .rule 10 0 (.revcond ⟨#[2,1], #[3], 1020, 1, #[[0,1]], [1]⟩ d6763 d6445 d6760 d6448)
theorem checked691 : source691.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source692 : OrdinarySource := .rule 11 0 (.revcond ⟨#[3], #[], 2044, 3, #[], [0]⟩ d6769 d6770 d6766 d6771)
theorem checked692 : source692.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source693 : OrdinarySource := .rule 12 0 (.revcond ⟨#[1024,768,128,64,32,16,8,4,2,1], #[1025,769,129,65,33,17,9,5,3], 2048, 1, #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9]], [9]⟩ d6779 d6780 d6778 d6783)
theorem checked693 : source693.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source694 : OrdinarySource := .rule 16 0 (.revcond ⟨#[65475,31], #[31], 32, 65475, #[[1]], [0]⟩ d6787 d6788 d6786 d6790)
theorem checked694 : source694.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
