import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source885 : OrdinarySource := .rule 15 0 (.cond ⟨#[2056,1032,520,40,24], #[2560,1536,40,24], 29127, 520, #[[0,2],[1,2],[3],[4]], [2]⟩ d8244 d8245)
theorem checked885 : source885.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source886 : OrdinarySource := .rule 14 0 (.sub ⟨#[12288,3073,769,129,65,33,17,9,5,3], #[8193,4097,769,129,65,33,17,9,5,3], #[12288,769,129,65,33,17,9,5,3], #[8193,4097,3073,769,129,65,33,17,9,5,3], #[[0],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9]], #[[0],[0],[],[],[],[],[],[],[],[],[]]⟩ d8247 d8248 d8250 d8251)
theorem checked886 : source886.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source887 : OrdinarySource := .rule 15 0 (.sub ⟨#[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,6], #[16386,8194,4098,2050,1026,514,258,130,66,34,18,10,6], #[16392,8200,4104,2056,1032,520,264,136,72,40,24,6], #[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12]], #[[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[9,11],[10,11],[12]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[0,12],[0]], #[[],[],[],[],[],[],[],[],[],[],[],[],[0],[0]]⟩ d8253 d5037 d8255 d1593)
theorem checked887 : source887.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source888 : OrdinarySource := .rule 16 0 (.sub ⟨#[37008,12288,80,48], #[37008,20480,12288,48], #[37008,12288,48], #[37008,20480,12288,80,48], #[[0],[1],[3]], #[[0],[2],[3]], #[[0],[],[1],[2],[3]], #[[],[1],[],[],[]]⟩ d8256 d8257 d8258 d8259)
theorem checked888 : source888.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source889 : OrdinarySource := .rule 16 0 (.sub ⟨#[65534,1], #[65529,6], #[65535], #[65528,6,1], #[[0,1]], #[[0,1]], #[[1],[0,1],[1]], #[[0],[0],[]]⟩ d7091 d8260 d3 d8262)
theorem checked889 : source889.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
