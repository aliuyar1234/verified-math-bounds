import MartonPFR.KLSemantics.Klstep28.Data

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def entry205 : CheckedKLRow := ⟨205, 1, (.bridge ⟨#[29,2], #[29,2], #[31], 1, 1, #[[0],[1]], #[[0,1]], []⟩ d1948 d1443 d1451 d1944)⟩
theorem checked205 : entry205.valid table rows columns.size = true := by decide +kernel

def entry206 : CheckedKLRow := ⟨206, 1, (.bridge ⟨#[3072,1023], #[3072,1023], #[4095], 255, 3327, #[[0],[1]], #[[0,1]], [0]⟩ d905 d1954 d1951 d1955)⟩
theorem checked206 : entry206.valid table rows columns.size = true := by decide +kernel

def entry207 : CheckedKLRow := ⟨207, 1, (.bridge ⟨#[3072,769,129,65,33,17,9,5,3], #[3072,769,129,65,33,17,9,5,3], #[769,129,65,33,17,9,5,3], 1025, 1025, #[[0],[1],[2],[3],[4],[5],[6],[7],[8]], #[[1],[2],[3],[4],[5],[6],[7],[8]], []⟩ d1956 d1957 d1960 d1963)⟩
theorem checked207 : entry207.valid table rows columns.size = true := by decide +kernel

def entry208 : CheckedKLRow := ⟨208, 1, (.bridge ⟨#[48,9,7], #[48,9,7], #[55,9], 17, 17, #[[0],[1],[2]], #[[0,2],[1]], []⟩ d1964 d1965 d1970 d1975)⟩
theorem checked208 : entry208.valid table rows columns.size = true := by decide +kernel

def entry209 : CheckedKLRow := ⟨209, 1, (.bridge ⟨#[512,256,128,64,44,28], #[512,256,128,64,44,28], #[540,284,156,92,48], 19, 19, #[[0],[1],[2],[3],[4],[5]], #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d1017 d1018 d1978 d1014)⟩
theorem checked209 : entry209.valid table rows columns.size = true := by decide +kernel

def entry210 : CheckedKLRow := ⟨210, 1, (.bridge ⟨#[8193,2049,513,257,129,65,33,17,9,5,3], #[8193,2049,513,257,129,65,33,17,9,5,3], #[65,33,17,9,5,3], 1, 1, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[5],[6],[7],[8],[9],[10]], []⟩ d1979 d1980 d1991 d2007)⟩
theorem checked210 : entry210.valid table rows columns.size = true := by decide +kernel

def entry211 : CheckedKLRow := ⟨211, 1, (.bridge ⟨#[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,385,97,17,9,5,3], #[8193,4097,2049,1025,513,97,17,9,5,3], 64, 64, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]], #[[0],[1],[2],[3],[4],[6],[7],[8],[9],[10]], []⟩ d1063 d1070 d1067 d1060)⟩
theorem checked211 : entry211.valid table rows columns.size = true := by decide +kernel

def entry212 : CheckedKLRow := ⟨212, 1, (.bridge ⟨#[833,53,3], #[833,53,3], #[53,3], 12, 12, #[[0],[1],[2]], #[[1],[2]], []⟩ d1071 d1072 d2008 d2011)⟩
theorem checked212 : entry212.valid table rows columns.size = true := by decide +kernel


end MartonPFR.Certificate.Klstep28.Semantic
