import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source825 : OrdinarySource := .inverse (.mix 1 0 d7751 d7751 d7747 d7747 d7747)
theorem checked825 : source825.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source826 : OrdinarySource := .inverse (.mix 1 1 d2024 d1963 d7759 d7768 d7778)
theorem checked826 : source826.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source827 : OrdinarySource := .inverse (.mix 1 1 d2020 d1963 d1996 d7786 d7796)
theorem checked827 : source827.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source828 : OrdinarySource := .rule 8 0 (.cyclic d7800 d7803 d7805 d7807 d7808 #[[3],[0,3],[1],[2]] #[[0,1],[2],[3],[0]])
theorem checked828 : source828.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source829 : OrdinarySource := .rule 9 0 (.cyclic d7813 d7816 d7819 d7821 d7507 #[[4],[0,1,4],[0,2,4],[0,3,4],[0,4]] #[[0,4],[1,4],[2,4],[3,4],[0]])
theorem checked829 : source829.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
