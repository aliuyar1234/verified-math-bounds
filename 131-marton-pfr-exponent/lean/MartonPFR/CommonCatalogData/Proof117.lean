import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source585 : OrdinarySource := .rule 12 0 (.sub ⟨#[384,93,61,3], #[3744,384,96,3], #[384,96,3], #[3741,384,93,61,3], #[[0],[1,2],[3]], #[[1],[2],[3]], #[[2],[0],[1],[2],[3]], #[[0],[],[],[],[]]⟩ d5701 d5703 d5705 d5706)
theorem checked585 : source585.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source586 : OrdinarySource := .rule 12 0 (.sub ⟨#[3856,144,80,48,8,4,2,1], #[3841,128,64,32,16,9,5,3], #[3857,144,80,48,9,5,3], #[3840,128,64,32,16,8,4,2,1], #[[0,7],[1],[2],[3],[4,7],[5,7],[6,7]], #[[0,4],[1,4],[2,4],[3,4],[5],[6],[7]], #[[7],[0,1,7],[0,2,7],[0,3,7],[0,7],[4],[5],[6],[7]], #[[0],[0],[0],[0],[0],[],[],[],[]]⟩ d5709 d5713 d5714 d5717)
theorem checked586 : source586.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source587 : OrdinarySource := .rule 12 0 (.sub ⟨#[4094,1], #[4093,2], #[4095], #[4092,2,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d5719 d5721 d384 d5722)
theorem checked587 : source587.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source588 : OrdinarySource := .rule 13 0 (.sub ⟨#[4097,2049,1025,513,257,129,65,33,17,9,6], #[4098,2050,1026,514,258,130,66,34,18,10,6], #[4104,2056,1032,520,264,136,72,40,24,6], #[4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10]], #[[0,9],[1,9],[2,9],[3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[10]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[0,10],[0]], #[[],[],[],[],[],[],[],[],[],[],[0],[0]]⟩ d5725 d5726 d5728 d1519)
theorem checked588 : source588.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source589 : OrdinarySource := .rule 16 0 (.sub ⟨#[49280,14464,1920,64,56,7], #[49159,14336,1792,128,71,63], #[49287,14464,1920,71,63], #[49152,14336,1792,128,64,56,7], #[[0,5],[1],[2],[3,5],[4,5]], #[[0,3],[1,3],[2,3],[4],[5]], #[[5],[0,1,5],[0,2,5],[0,5],[3],[4],[5]], #[[0],[0],[0],[0],[],[],[]]⟩ d5733 d5739 d5740 d5744)
theorem checked589 : source589.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
