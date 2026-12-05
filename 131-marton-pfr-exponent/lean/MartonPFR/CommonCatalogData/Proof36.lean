import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source180 : OrdinarySource := .inverse (.mix 1 0 d1705 d1705 d1704 d1704 d1704)
theorem checked180 : source180.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source181 : OrdinarySource := .inverse (.mix 1 0 d1720 d1720 d1715 d1715 d1715)
theorem checked181 : source181.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source182 : OrdinarySource := .inverse (.mix 1 0 d1739 d1739 d1738 d1738 d1738)
theorem checked182 : source182.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source183 : OrdinarySource := .inverse (.mix 1 0 d1754 d1754 d1749 d1749 d1749)
theorem checked183 : source183.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source184 : OrdinarySource := .inverse (.mix 1 0 d1775 d1775 d1768 d1768 d1768)
theorem checked184 : source184.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
