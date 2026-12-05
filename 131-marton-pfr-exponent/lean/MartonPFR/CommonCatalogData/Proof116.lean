import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source580 : OrdinarySource := .rule 12 0 (.sub ⟨#[3104,800,224,16,12,3], #[3075,768,192,32,19,15], #[3107,800,224,19,15], #[3072,768,192,32,16,12,3], #[[0,5],[1],[2],[3,5],[4,5]], #[[0,3],[1,3],[2,3],[4],[5]], #[[5],[0,1,5],[0,2,5],[0,5],[3],[4],[5]], #[[0],[0],[0],[0],[],[],[]]⟩ d5659 d5663 d5664 d5667)
theorem checked580 : source580.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source581 : OrdinarySource := .rule 22 0 (.sub ⟨#[3145728,1048575], #[3407871,786432], #[4194303], #[3145728,786432,262143], #[[0,1]], #[[0,1]], #[[0],[0,1],[0]], #[[],[0],[0]]⟩ d5670 d5672 d4742 d5675)
theorem checked581 : source581.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source582 : OrdinarySource := .rule 12 0 (.sub ⟨#[3168,608,352,224,16,8,4,3], #[3075,512,256,128,96,19,11,7], #[3171,608,352,224,19,11,7], #[3072,512,256,128,96,16,8,4,3], #[[0,7],[1],[2],[3],[4,7],[5,7],[6,7]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7]], #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6],[7]], #[[0],[0],[0],[0],[0],[],[],[],[]]⟩ d5678 d5682 d5683 d5688)
theorem checked582 : source582.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source583 : OrdinarySource := .rule 15 0 (.sub ⟨#[32766,1], #[32761,6], #[32767], #[32760,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5690 d5693 d5166 d5695)
theorem checked583 : source583.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source584 : OrdinarySource := .rule 15 0 (.sub ⟨#[32766,1], #[32765,2], #[32767], #[32764,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5690 d5697 d5166 d5699)
theorem checked584 : source584.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
