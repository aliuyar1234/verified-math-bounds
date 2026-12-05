import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source275 : OrdinarySource := .rule 8 170 (.cond ⟨#[130,10], #[130], 2, 0, #[[0]], []⟩ d3137 d3138)
theorem checked275 : source275.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source276 : OrdinarySource := .rule 8 170 (.cond ⟨#[130,66,34,18,10,5], #[130,66,34,18,10], 17, 0, #[[0],[1],[2],[3],[4]], []⟩ d3145 d3150)
theorem checked276 : source276.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source277 : OrdinarySource := .rule 48 187649984473770 (.cond ⟨#[140737505132544,70368760954880,35184388866048,17592202821632,8796109799424,4398063288320,2199040032768,1099528404992,549772591104,274894684160,137455730688,68736253952,34376515584,17196646400,8606711808,4311744512,2164260864,1090519040,553648128,285212672,150994944,83886080,50331648,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[140746078289920,70377334112256,35192962023424,17600775979008,8804682956800,4406636445696,2207613190144,1108101562368,558345748480,274894684160,146028888064,68736253952,42949672960,17196646400,4311744512,2164260864,1090519040,553648128,285212672,150994944,83886080,50331648,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 8589934593, 0, #[[0,14],[1,14],[2,14],[3,14],[4,14],[5,14],[6,14],[7,14],[8,14],[9],[10,14],[11],[12,14],[13],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[30],[31],[32],[33],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45]], []⟩ d3158 d3169)
theorem checked277 : source277.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source278 : OrdinarySource := .rule 15 10922 (.cond ⟨#[16386,4098,1026,258,130,66,34,18,10,6], #[130,66,34,18,10,6], 3, 130, #[[4],[5],[6],[7],[8],[9]], [4]⟩ d3170 d3176)
theorem checked278 : source278.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source279 : OrdinarySource := .rule 8 170 (.cond ⟨#[165,90], #[255], 15, 0, #[[0,1]], []⟩ d3177 d3178)
theorem checked279 : source279.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
