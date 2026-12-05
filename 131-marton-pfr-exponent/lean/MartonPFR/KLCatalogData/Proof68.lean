import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source340 : KLSource := .elementary (.shannon ⟨#[65533,2], #[65534,1], #[65535], #[65532,2,1], #[[0,1]], #[[0,1]], #[[1],[1],[0,1]], #[[0],[],[0]]⟩ d4131 d946 d417 d4134)
theorem checked340 : source340.check meanings = true := by decide +kernel

def source341 : KLSource := .elementary (.coarsen ⟨#[1536,387,67,35,19,11,7], #[1536,387,35,19,11,7], 515, 0, #[[0],[1],[3],[4],[5],[6]], []⟩ d4135 d4136)
theorem checked341 : source341.check meanings = true := by decide +kernel

def source342 : KLSource := .elementary (.coarsen ⟨#[34359738368,17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64], #[34359738432,17179869248,8589934656,4294967360,2147483712,1073741888,536870976,268435520,134217792,67108928,33554496,16777280,8388672,4194368,2097216,1048640,524352,262208,131136,65600,32832,16448,8256,4160,2112,1088,576,320,192], 63, 64, #[[0,29],[1,29],[2,29],[3,29],[4,29],[5,29],[6,29],[7,29],[8,29],[9,29],[10,29],[11,29],[12,29],[13,29],[14,29],[15,29],[16,29],[17,29],[18,29],[19,29],[20,29],[21,29],[22,29],[23,29],[24,29],[25,29],[26,29],[27,29],[28,29]], [29]⟩ d4154 d4155)
theorem checked342 : source342.check meanings = true := by decide +kernel

def source343 : KLSource := .elementary (.bridge ⟨#[1536,385,97,17,9,5,3], #[1536,385,97,17,9,5,3], #[385,97,17,9,5,3], 513, 513, #[[0],[1],[2],[3],[4],[5],[6]], #[[1],[2],[3],[4],[5],[6]], []⟩ d4156 d4157 d4158 d4159)
theorem checked343 : source343.check meanings = true := by decide +kernel

def source344 : KLSource := .inverse ⟨1, 1, 1, 0, d4174, d4174, d4171, d4171, d4171⟩
theorem checked344 : source344.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
