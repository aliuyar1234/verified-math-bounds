import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source775 : OrdinarySource := .inverse (.mix 1 0 d7351 d7351 d7348 d7348 d7348)
theorem checked775 : source775.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source776 : OrdinarySource := .inverse (.mix 1 0 d7372 d7372 d7366 d7366 d7366)
theorem checked776 : source776.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source777 : OrdinarySource := .inverse (.mix 1 0 d7383 d7383 d7382 d7382 d7382)
theorem checked777 : source777.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source778 : OrdinarySource := .inverse (.mix 283 412 d5818 d7404 d7387 d7394 d7401)
theorem checked778 : source778.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source779 : OrdinarySource := .inverse (.mix 1 1 d1963 d1616 d7409 d7415 d7423)
theorem checked779 : source779.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
