import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source495 : OrdinarySource := .rule 5 0 (.revcond ⟨#[8,4,3], #[11,7], 16, 3, #[[0,2],[1,2]], [2]⟩ d5096 d1985 d5094 d1984)
theorem checked495 : source495.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source496 : OrdinarySource := .rule 5 0 (.revcond ⟨#[14,1], #[15], 16, 1, #[[0,1]], [1]⟩ d5101 d5102 d5100 d5105)
theorem checked496 : source496.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source497 : OrdinarySource := .rule 49 0 (.revcond ⟨#[281474976710656,140737488355328,70368744177664,35184372088832,17592186044416,8796093022208,4398046511104,2199023255552,1099511627776,549755813888,274877906944,137438953472,68719476736,34359738368,17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1], #[281474976710657,140737488355329,70368744177665,35184372088833,17592186044417,8796093022209,4398046511105,2199023255553,1099511627777,549755813889,274877906945,137438953473,68719476737,34359738369,17179869185,8589934593,4294967297,2147483649,1073741825,536870913,268435457,134217729,67108865,33554433,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], 16777216, 1, #[[0,47],[1,47],[2,47],[3,47],[4,47],[5,47],[6,47],[7,47],[8,47],[9,47],[10,47],[11,47],[12,47],[13,47],[14,47],[15,47],[16,47],[17,47],[18,47],[19,47],[20,47],[21,47],[22,47],[23,47],[24,47],[25,47],[26,47],[27,47],[28,47],[29,47],[30,47],[31,47],[32,47],[33,47],[34,47],[35,47],[36,47],[37,47],[38,47],[39,47],[40,47],[41,47],[42,47],[43,47],[44,47],[45,47],[46,47]], [47]⟩ d5128 d5129 d5125 d5132)
theorem checked497 : source497.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source498 : OrdinarySource := .rule 9 0 (.revcond ⟨#[128,64,57,5,3], #[185,121,5,3], 256, 57, #[[0,2],[1,2],[3],[4]], [2]⟩ d5138 d5139 d5137 d5142)
theorem checked498 : source498.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source499 : OrdinarySource := .rule 12 0 (.revcond ⟨#[4092], #[], 3, 4092, #[], [0]⟩ d5148 d5149 d5145 d5150)
theorem checked499 : source499.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
