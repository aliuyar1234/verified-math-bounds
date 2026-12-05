import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source455 : OrdinarySource := .rule 48 0 (.cond ⟨#[140737505132544,70368760954880,35184388866048,17592202821632,8796109799424,4398063288320,2199040032768,1099528404992,549772591104,274894684160,137455730688,68736253952,34376515584,17196646400,8606711808,4311744512,2164260864,1090519040,553648128,285212672,150994944,83886080,50331648,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[141836999983104,71468255805440,36283883716608,18691697672192,9895604649984,5497558138880,3298534883328,549772591104,274894684160,137455730688,68736253952,34376515584,17196646400,8606711808,4311744512,2164260864,1090519040,553648128,285212672,150994944,83886080,50331648,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 16777217, 1099528404992, #[[0,7],[1,7],[2,7],[3,7],[4,7],[5,7],[6,7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28],[29],[30],[31],[32],[33],[34],[35],[36],[37],[38],[39],[40],[41],[42],[43],[44],[45]], [7]⟩ d233 d4832)
theorem checked455 : source455.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source456 : OrdinarySource := .rule 11 0 (.cond ⟨#[1408,896,112,8,4,2,1], #[1408,896,127], 447, 0, #[[0],[1],[2,3,4,5,6]], []⟩ d4845 d4846)
theorem checked456 : source456.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source457 : OrdinarySource := .rule 11 0 (.cond ⟨#[1408,896,127], #[1408,896], 447, 1535, #[[0],[1]], [0, 2]⟩ d4846 d4851)
theorem checked457 : source457.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source458 : OrdinarySource := .rule 14 0 (.cond ⟨#[14464,1920,71,63], #[16128,71,63], 135, 0, #[[0,1],[2],[3]], []⟩ d4852 d4861)
theorem checked458 : source458.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source459 : OrdinarySource := .rule 14 0 (.cond ⟨#[14720,1280,768,121,5,3], #[1280,768,121,5,3], 185, 0, #[[1],[2],[3],[4],[5]], []⟩ d4862 d4871)
theorem checked459 : source459.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
