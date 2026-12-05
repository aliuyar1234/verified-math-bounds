import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source595 : OrdinarySource := .rule 25 0 (.sub ⟨#[8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16777217,8388609,6291456,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[8388609,6291456,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16777217,8388609,4194305,2097153,1048577,524289,262145,131073,65537,32769,16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[0],[1,2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22]], #[[0],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩ d5792 d5795 d5797 d661)
theorem checked595 : source595.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source596 : OrdinarySource := .rule 7 0 (.sub ⟨#[89,5,3], #[89,48,3], #[89,3], #[89,48,5,3], #[[0],[2]], #[[0],[2]], #[[0],[],[1],[2]], #[[],[1],[],[]]⟩ d5798 d5799 d5800 d5801)
theorem checked596 : source596.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source597 : OrdinarySource := .rule 10 0 (.sub ⟨#[968,40,24,4,2,1], #[961,32,16,8,5,3], #[969,40,24,5,3], #[960,32,16,8,4,2,1], #[[0,5],[1],[2],[3,5],[4,5]], #[[0,3],[1,3],[2,3],[4],[5]], #[[5],[0,1,5],[0,2,5],[0,5],[3],[4],[5]], #[[0],[0],[0],[0],[],[],[]]⟩ d5804 d5807 d5808 d5810)
theorem checked597 : source597.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source598 : OrdinarySource := .inverse (.mix 1 0 d5818 d5818 d5817 d5817 d5817)
theorem checked598 : source598.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source599 : OrdinarySource := .inverse (.mix 1 0 d5826 d5826 d5825 d5825 d5825)
theorem checked599 : source599.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
