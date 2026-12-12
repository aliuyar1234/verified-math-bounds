module

public import FEI.Curvature

/-! The contribution of a single coordinate to the quantity T in §7.1. -/
@[expose] public section
noncomputable section
namespace FEI
open Cube Real
open scoped Classical
variable {a : Cube}

def coordCost (x : Bias) (p : Law a) (u v : Fn a) :=
  ∑ s : a.X, if s = a.nil then -bitVar x * G (mean p v - mean p u)
    else ent (P (x,p) (sign (mux u v)) (false,s)) +
      ent (P (x,p) (sign (mux u v)) (true,s)) -
      ent (P (x,p) (sign (mux u v)) (false,s) + P (x,p) (sign (mux u v)) (true,s)) +
      P (x,p) (sign (mux u v)) (true,s) * log (bitVar x)

end FEI
