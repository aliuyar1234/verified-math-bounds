import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source655 : OrdinarySource := .rule 5 0 (.bridge ⟨#[30,1], #[31], #[], 3, 2, #[[0,1]], #[], [1]⟩ d6467 d831 d6468 d6470)
theorem checked655 : source655.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source656 : OrdinarySource := .rule 6 0 (.bridge ⟨#[32,16,8,4,2], #[34,18,10,6], #[], 3, 1, #[[0,4],[1,4],[2,4],[3,4]], #[], [4]⟩ d5937 d56 d5936 d6471)
theorem checked656 : source656.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source657 : OrdinarySource := .rule 12 0 (.bridge ⟨#[4094,1], #[4095], #[], 3, 2, #[[0,1]], #[], [1]⟩ d6472 d831 d6473 d6474)
theorem checked657 : source657.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source658 : OrdinarySource := .rule 14 0 (.sub ⟨#[9200,5104,3056,2032,8,4,2,1], #[8192,4096,2048,1024,1009,9,5,3], #[9201,5105,3057,2033,9,5,3], #[8192,4096,2048,1024,1008,8,4,2,1], #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7]], #[[],[0,1],[0,2],[0,3],[0],[4],[5],[6],[7]], #[[0],[0],[0],[0],[0],[],[],[],[]]⟩ d6477 d6481 d6482 d6486)
theorem checked658 : source658.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source659 : OrdinarySource := .rule 29 0 (.sub ⟨#[469762047,67108864], #[536870910,1], #[536870911], #[469762046,67108864,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d6488 d6490 d6491 d6493)
theorem checked659 : source659.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
