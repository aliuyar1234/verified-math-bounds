import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source310 : KLSource := .elementary (.bridge ⟨#[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12,3], #[2097156,1048580,524292,262148,131076,65540,32772,16388,8196,4100,2052,1028,516,260,132,68,36,20,12], 5, 5, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d3255 d3913 d3915 d3259)
theorem checked310 : source310.check meanings = true := by decide +kernel

def source311 : KLSource := .elementary (.bridge ⟨#[31], #[31], #[], 1, 1, #[[0]], #[], []⟩ d3916 d3917 d3919 d3922)
theorem checked311 : source311.check meanings = true := by decide +kernel

def source312 : KLSource := .elementary (.bridge ⟨#[32767], #[32767], #[], 1, 1, #[[0]], #[], []⟩ d3923 d3924 d3927 d3931)
theorem checked312 : source312.check meanings = true := by decide +kernel

def source313 : KLSource := .elementary (.bridge ⟨#[32770,16386,8194,4098,2050,1026,514,387,66,34,18,10,6], #[32770,16386,8194,4098,2050,1026,514,387,66,34,18,10,6], #[32770,16386,8194,4098,2050,1026,514,66,34,18,10,6], 130, 130, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[1],[2],[3],[4],[5],[6],[8],[9],[10],[11],[12]], []⟩ d3932 d3933 d3936 d3939)
theorem checked313 : source313.check meanings = true := by decide +kernel

def source314 : KLSource := .elementary (.bridge ⟨#[3855,128,64,32,31], #[3855,159,95,63], #[3855,128,64,32], 15, 16, #[[0],[1,4],[2,4],[3,4]], #[[0],[1],[2],[3]], [4]⟩ d332 d3940 d3947 d3948)
theorem checked314 : source314.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
