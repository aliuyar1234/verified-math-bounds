import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source390 : OrdinarySource := .inverse (.mix 1 0 d4252 d4252 d4249 d4249 d4249)
theorem checked390 : source390.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source391 : OrdinarySource := .inverse (.mix 1 0 d4257 d4257 d4255 d4255 d4255)
theorem checked391 : source391.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source392 : OrdinarySource := .inverse (.mix 1 0 d4272 d4272 d4269 d4269 d4269)
theorem checked392 : source392.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source393 : OrdinarySource := .inverse (.mix 1 1 d4288 d4292 d4276 d4281 d4287)
theorem checked393 : source393.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source394 : OrdinarySource := .inverse (.mix 1 1 d4322 d4326 d4300 d4309 d4318)
theorem checked394 : source394.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
