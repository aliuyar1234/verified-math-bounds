import MartonPFR.KLCatalogData.Data20

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source130 : KLSource := .elementary (.bridge ⟨#[48,15], #[48,15], #[63], 1, 1, #[[0],[1]], #[[0,1]], []⟩ d1555 d936 d943 d1552)
theorem checked130 : source130.check meanings = true := by decide +kernel

def source131 : KLSource := .elementary (.bridge ⟨#[512,256,128,64,44,28], #[512,256,128,64,44,28], #[540,284,156,92,48], 19, 19, #[[0],[1],[2],[3],[4],[5]], #[[0,5],[1,5],[2,5],[3,5],[4,5]], []⟩ d404 d405 d1558 d401)
theorem checked131 : source131.check meanings = true := by decide +kernel

def source132 : KLSource := .elementary (.bridge ⟨#[524289,262144,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[524289,262144,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[786433,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 1048577, 1048577, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], #[[0,1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18]], []⟩ d1567 d430 d1570 d1564)
theorem checked132 : source132.check meanings = true := by decide +kernel

def source133 : KLSource := .elementary (.bridge ⟨#[524289,262145,131073,65537,32769,16385,8193,4097,2049,1536,257,129,65,33,17,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,1536,257,129,65,33,17,9,5,3], #[524289,262145,131073,65537,32769,16385,8193,4097,2049,257,129,65,33,17,9,5,3], 513, 1025, #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17]], #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[10],[11],[12],[13],[14],[15],[16],[17]], [9]⟩ d1571 d1572 d1575 d1579)
theorem checked133 : source133.check meanings = true := by decide +kernel

def source134 : KLSource := .elementary (.bridge ⟨#[56,5,3], #[56,5,3], #[5,3], 9, 9, #[[0],[1],[2]], #[[1],[2]], []⟩ d1580 d1581 d1583 d1586)
theorem checked134 : source134.check meanings = true := by decide +kernel


end MartonPFR.Certificate.R5KL
