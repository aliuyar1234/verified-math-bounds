import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source610 : OrdinarySource := .inverse (.mix 1 0 d5971 d5971 d5967 d5967 d5967)
theorem checked610 : source610.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source611 : OrdinarySource := .inverse (.mix 1 0 d5986 d5986 d5981 d5981 d5981)
theorem checked611 : source611.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source612 : OrdinarySource := .inverse (.mix 1 0 d6003 d6003 d5998 d5998 d5998)
theorem checked612 : source612.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source613 : OrdinarySource := .inverse (.mix 1 0 d6020 d6020 d6015 d6015 d6015)
theorem checked613 : source613.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source614 : OrdinarySource := .inverse (.mix 1 0 d4150 d4150 d6042 d6042 d6042)
theorem checked614 : source614.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
