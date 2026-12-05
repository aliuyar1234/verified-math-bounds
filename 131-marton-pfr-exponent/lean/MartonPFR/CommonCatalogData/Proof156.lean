import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source780 : OrdinarySource := .rule 8 0 (.cyclic d7427 d7430 d7433 d7434 d6554 #[[3],[0,1,3],[0,2,3],[0,3]] #[[0,3],[1,3],[2,3],[0]])
theorem checked780 : source780.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source781 : OrdinarySource := .rule 9 0 (.cyclic d7438 d7442 d6302 d6697 d6700 #[[1],[0,1]] #[[0,1],[0]])
theorem checked781 : source781.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source782 : OrdinarySource := .rule 14 0 (.cyclic d7446 d7450 d7451 d7148 d7145 #[[9],[0,1,9],[0,2,9],[0,3,9],[0,4,9],[0,9],[5],[6],[7],[8]] #[[0,5],[1,5],[2,5],[3,5],[4,5],[6],[7],[8],[9],[0]])
theorem checked782 : source782.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source783 : OrdinarySource := .rule 7 0 (.cyclic d7454 d7457 d7459 d7460 d6754 #[[2],[0,1,2],[0,2]] #[[0,2],[1,2],[0]])
theorem checked783 : source783.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source784 : OrdinarySource := .rule 23 0 (.bridge ⟨#[4194306,2097154,1048578,514,258,130,66,34,18,10,6], #[514,258,130,66,34,18,10,6], #[4194306,2097154,1048578,514,258,130,66,34,18,10,6], 3, 3, #[[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], []⟩ d7461 d7462 d7465 d7468)
theorem checked784 : source784.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
