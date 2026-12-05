import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source170 : OrdinarySource := .rule 10 0 (.sub ⟨#[816,176,112,8,4,3], #[771,128,64,48,11,7], #[819,176,112,11,7], #[768,128,64,48,8,4,3], #[[0,5],[1],[2],[3,5],[4,5]], #[[0,3],[1,3],[2,3],[4],[5]], #[[5],[0,1,5],[0,2,5],[0,5],[3],[4],[5]], #[[0],[0],[0],[0],[],[],[]]⟩ d1580 d1583 d1584 d1589)
theorem checked170 : source170.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source171 : OrdinarySource := .rule 15 0 (.sub ⟨#[8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[4097,2049,1025,513,257,129,65,33,17,9,5,3], #[16385,8193,4097,2049,1025,513,257,129,65,33,17,9,5,3], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]], #[[0],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩ d1590 d1591 d1592 d1593)
theorem checked171 : source171.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source172 : OrdinarySource := .inverse (.mix 1 0 d1599 d1599 d1598 d1598 d1598)
theorem checked172 : source172.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source173 : OrdinarySource := .inverse (.mix 1 0 d1608 d1608 d1607 d1607 d1607)
theorem checked173 : source173.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source174 : OrdinarySource := .inverse (.mix 1 0 d1616 d1616 d1615 d1615 d1615)
theorem checked174 : source174.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
