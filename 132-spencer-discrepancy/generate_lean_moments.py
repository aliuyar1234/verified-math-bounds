"""Generate exact polynomial witnesses for the signed one-coordinate moments."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial, lcm
from pathlib import Path
import r2_cert as source

ROOT = Path(__file__).resolve().parent / "lean" / "SpencerDiscrepancy" / "MomentData"


def rat(x):
    x = Q(x)
    if x.denominator == 1:
        return f"({x.numerator})" if x < 0 else str(x.numerator)
    return f"({x.numerator}/{x.denominator})"


def upper_exp(x):
    y = x / 4
    v = (sum(y**j / factorial(j) for j in range(21)) +
         abs(y)**21 * Q(22, factorial(21)*21))**4
    return Q(-(-v*10**15//1),10**15)


def coefficients(eta, v, c, U):
    z = [Q(1), Q(-1)]
    z2 = source.pmul(z,z)
    a = eta**2
    den = source.scale(source.padd([15], source.scale(z2,6*a)),15+a)
    num = source.scale(source.pmul(z, source.padd([15],source.scale(z2,a))),15+6*a)
    diff = source.padd(den,source.scale(num,-1))
    assert diff[0] == 0
    lin = [2*c-v,-c]
    terms = [Q(0)]
    power = [Q(1)]
    for j in range(1,26):
        power = source.pmul(power,lin)
        terms = source.padd(terms,[Q(0)]*(j-1)+source.scale(power,Q(1,factorial(j))))
    return source.padd(source.pmul(den,terms),source.scale(diff[1:],-(U-1)/2))


def export(name, params, sample):
    eta = params[2]
    out = ROOT / name
    out.mkdir(parents=True,exist_ok=True)
    for i, (temp,c) in enumerate(zip(source.TEMPERATURES,params[3],strict=True)):
        for sign,label in [(-1,"Neg"),(1,"Pos")]:
            v = temp*sign
            U = upper_exp(-2*v)
            coeffs = coefficients(eta,v,c,U)
            scale = lcm(*(x.denominator for x in coeffs))
            coeffs = [int(x*scale) for x in coeffs]
            cell = f"T{i:02}{label}"
            ns = f"SpencerDiscrepancy.MomentData.{name}.{cell}"
            numbers = ",\n  ".join(str(x) for x in coeffs)
            text = f"""import SpencerDiscrepancy.Moments
import SpencerDiscrepancy.PolynomialCheck

/-! Exact moment certificate at the signed temperature {v} for branch {name}. -/

namespace {ns}

open SpencerDiscrepancy.Moments SpencerDiscrepancy.PolynomialCheck Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def coeffs : List Int := [
  {numbers}]

theorem checked : check 8 coeffs = true := by decide

private theorem identity (t : ℝ) :
    {scale} * (den {rat(eta)} (1-t) *
      (expPoly 25 (t * ({rat(c)} * (2-t) - {rat(v)}))-1) -
      (den {rat(eta)} (1-t)-num {rat(eta)} (1-t))*({rat(U)}-1)/2) =
      t * eval coeffs t := by
  norm_num [coeffs, eval, expPoly, num, den, sum_range_succ, Nat.factorial]
  ring

theorem bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : num {rat(eta)} x ≤ den {rat(eta)} x) :
    moment {rat(eta)} x {rat(v)} ≤ Real.exp ({rat(c)}*(1-x^2)) := by
  refine endpoint_of_polynomial _ _ _ _ {rat(U)} ?_ hm ?_
  · have h := exp_upper (-2*{rat(v)}) (by norm_num)
    apply h.trans
    norm_num [expPoly,sum_range_succ,Nat.factorial]
  · have h := sound 8 coeffs checked (x := 1-x) (by linarith) (by linarith)
    have h' := mul_nonneg (sub_nonneg.mpr hx') h
    rw [← identity] at h'
    have h1 : 1-(1-x)=x := by ring
    have h2 : 2-(1-x)=1+x := by ring
    rw [h1,h2] at h'
    exact nonneg_of_mul_nonneg_right h' (by norm_num)

end {ns}
"""
            (out / f"{cell}.lean").write_text(text)
            if sample:
                return

    modules = [f"T{i:02}{sign}" for i in range(len(source.TEMPERATURES)) for sign in ("Neg","Pos")]
    ns = f"SpencerDiscrepancy.MomentData.{name}"
    imports = "\n".join(f"import {ns}.{mod}" for mod in modules)
    def vector(vs):
        return "![" + ", ".join(map(rat, vs)) + "]"
    t = [Q(1),-Q(1)]
    t2 = source.pmul(t,t)
    a = eta**2
    den = source.scale(source.padd([15],source.scale(t2,6*a)),15+a)
    num = source.scale(source.pmul(t,source.padd([15],source.scale(t2,a))),15+6*a)
    _,a1,a2,a3 = source.padd(den,source.scale(num,-1))
    cases = []
    for i,lam in enumerate(source.TEMPERATURES):
        cases.append("  · apply unit_interval_moment _ _ _ (by norm_num) mean_le "
                     f"(by simpa only [neg_div] using T{i:02}Neg.bound) T{i:02}Pos.bound hx hv")
    (ROOT / f"{name}.lean").write_text(f"""{imports}
import SpencerDiscrepancy.MomentExtension

/-! All seventeen certified temperatures for branch {name}. -/

namespace {ns}

open SpencerDiscrepancy.Moments

noncomputable def temperatures : Fin 17 → ℝ := {vector(source.TEMPERATURES)}
noncomputable def costs : Fin 17 → ℝ := {vector(params[3])}

theorem mean_le (x : ℝ) (_ : 0 ≤ x) (hx : x ≤ 1) : num {rat(eta)} x ≤ den {rat(eta)} x := by
  let t := 1-x
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have he : den {rat(eta)} x - num {rat(eta)} x =
      t*({rat(a1)} + t*({rat(a2)}+t*{rat(a3)})) := by unfold den num t; ring
  rw [← sub_nonneg, he]
  positivity

theorem moments (i : Fin 17) {{x v : ℝ}} (hx : |x| ≤ 1) (hv : |v| ≤ 1) :
    moment {rat(eta)} x (temperatures i*v) ≤ Real.exp (costs i*(1-x^2)) := by
  fin_cases i
""" + "\n".join(cases) + f"\n\nend {ns}\n")


if __name__ == "__main__":
    p=ArgumentParser()
    p.add_argument("--sample",action="store_true")
    args=p.parse_args()
    export("A",source.ROUND_A,args.sample)
    if not args.sample:
        export("B",source.ROUND_B,False)
