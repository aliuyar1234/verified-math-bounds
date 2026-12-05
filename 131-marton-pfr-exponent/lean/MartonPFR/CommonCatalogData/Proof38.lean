import MartonPFR.CommonCatalogData.Data53
import MartonPFR.CommonCatalogData.FastTable

open Convexity

namespace MartonPFR.Certificate.R5Common

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def source190 : OrdinarySource := .inverse (.mix 1 0 d1858 d1858 d1857 d1857 d1857)
theorem checked190 : source190.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source191 : OrdinarySource := .inverse (.mix 1 0 d1896 d1896 d1894 d1894 d1894)
theorem checked191 : source191.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source192 : OrdinarySource := .inverse (.mix 1 0 d1910 d1910 d1906 d1906 d1906)
theorem checked192 : source192.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source193 : OrdinarySource := .inverse (.mix 1 0 d1927 d1927 d1922 d1922 d1922)
theorem checked193 : source193.check meanings = true := by rw [meanings_eq_fast]; decide +kernel

def source194 : OrdinarySource := .inverse (.mix 1 1 d1959 d1963 d1936 d1945 d1954)
theorem checked194 : source194.check meanings = true := by rw [meanings_eq_fast]; decide +kernel


end MartonPFR.Certificate.R5Common
