import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source175 : OrdinarySource := .inverse (.mix 1 0 d1631 d1631 d1625 d1625 d1625)
theorem checked175 : source175.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source176 : OrdinarySource := .inverse (.mix 1 0 d1647 d1647 d1641 d1641 d1641)
theorem checked176 : source176.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source177 : OrdinarySource := .inverse (.mix 1 0 d1665 d1665 d1659 d1659 d1659)
theorem checked177 : source177.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source178 : OrdinarySource := .inverse (.mix 1 0 d1680 d1680 d1675 d1675 d1675)
theorem checked178 : source178.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source179 : OrdinarySource := .inverse (.mix 1 0 d1695 d1695 d1693 d1693 d1693)
theorem checked179 : source179.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
