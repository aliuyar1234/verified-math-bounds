import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source855 : OrdinarySource := .rule 20 0 (.sub ⟨#[1048574,1], #[1048569,6], #[1048575], #[1048568,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5582 d8000 d5578 d8003)
theorem checked855 : source855.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source856 : OrdinarySource := .rule 24 0 (.sub ⟨#[12582912,4194303], #[13631487,3145728], #[16777215], #[12582912,3145728,1048575], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d8005 d8007 d4705 d8010)
theorem checked856 : source856.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source857 : OrdinarySource := .rule 8 0 (.sub ⟨#[177,13,3], #[177,96,3], #[177,3], #[177,96,13,3], #[[0],[2]], #[[0],[2]], #[[0],[],[1],[2]], #[[],[1],[],[]]⟩ d8011 d8012 d8013 d8014)
theorem checked857 : source857.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source858 : OrdinarySource := .rule 28 0 (.sub ⟨#[268435452,3], #[268435443,12], #[268435455], #[268435440,12,3], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d8015 d8018 d4735 d8021)
theorem checked858 : source858.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source859 : OrdinarySource := .rule 10 0 (.sub ⟨#[515,259,143,79,32,16], #[524,268,128,64,47,31], #[531,275,159,95,48], #[515,259,128,64,32,16,15], #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[[0,5],[1,5],[2,5],[3,5],[4,5]], #[[0],[1],[0,2],[0,3],[4],[5],[0]], #[[],[],[0],[0],[],[],[0]]⟩ d8023 d8026 d8027 d8031)
theorem checked859 : source859.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
