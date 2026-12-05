from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
import verify_r2 as r

def mul(a,b):
    v=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): v[i+j]+=x*y
    return v

def quotient(p,roots):
    for x in roots:
        q=[F(0)]*(len(p)-1)
        carry=p[-1]
        for j in reversed(range(len(q))):
            q[j]=carry
            carry=p[j]+x*carry
        assert carry==0
        p=q
    return p

def lit(v):
    return str(v.numerator) if v.denominator==1 else f'({v.numerator}/{v.denominator})'

out = ['import Init','namespace Reed.Hermite','open Std Lean.Grind',
       'inductive Node where','  | '+ ' | '.join('n'+str(i) for i in range(8)),
       'deriving DecidableEq, Repr',
       'structure Data (K : Type) where','  a : K','  b : K','  c : K',
       *[f'  {s}{j} : K' for s,n in [('p',5),('t',4),('k',3),('u',1),('v',2),('w',3)] for j in range(n)],
       'variable {K : Type} [Field K]','def data : Node → Data K']
for n,(aa,bb,cc) in enumerate(r.OFFER_NODES):
    a,b,c=(F(v,100) for v in (aa,bb,cc))
    ts=r.offer_terms(a,b,c)
    p=[2*ts[2,('B',)*j] for j in range(5)]
    t=r.triple_poly(a)
    k=[30*ts[4,('U',)*j]*6**j for j in range(3)]
    def error(co,ds,sgn):
        for v in ds: co=mul(co,[1,-v])
        co[0]-=1
        return [v*sgn for v in co]
    u=quotient(error(p,[F(1,2)],-1),[0,c,c,F(3,4),F(3,4)])
    v=quotient(error(t,[1,1],1),[0,a,a,F(2,3)])
    w=quotient(error(k,[F(1,2),F(2,3),F(3,4)],-1),[0,b,b])
    nums=[a,b,c,*p,*t,*k,*u,-v[0],-(v[0]+F(2,3)*v[1]),w[0],w[0]+w[1]/2,sum(w)]
    out.append(f'  | .n{n} => ⟨'+','.join(lit(F(x)) for x in nums)+'⟩')
out += ["""
def pair (d : Data K) (x : K) := d.p0+x*(d.p1+x*(d.p2+x*(d.p3+x*d.p4)))
def triple (d : Data K) (x : K) := d.t0+x*(d.t1+x*(d.t2+x*d.t3))
def quartet (d : Data K) (x : K) := d.k0+x*(d.k1+x*d.k2)
def linear (d : Data K) (x : K) := d.v0*(1-3*x/2)+d.v1*(3*x/2)
def quadratic (d : Data K) (x : K) := d.w0*(1-x)^2+2*d.w1*x*(1-x)+d.w2*x^2

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem identities (n : Node) (x : K) :
    let d := data (K := K) n
    1-pair d x*(1-x/2) = d.u0*x*(x-d.c)^2*(x-3/4)^2 ∧
    triple d x*(1-x)^2-1 = x*(x-d.a)^2*(2/3-x)*linear d x ∧
    1-quartet d x*(1-x/2)*(1-2*x/3)*(1-3*x/4) = x*(x-d.b)^2*quadratic d x := by
  cases n <;> simp only [data,pair,triple,quartet,linear,quadratic] <;> grind

theorem positiveCoefficients (n : Node) :
    let d := data (K := K) n
    0 < d.u0 ∧ 0 ≤ d.v0 ∧ 0 ≤ d.v1 ∧ 0 ≤ d.w0 ∧ 0 ≤ d.w1 ∧ 0 ≤ d.w2 := by
  cases n <;> simp only [data] <;> grind

theorem remainderSigns (n : Node) (x : K) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let d := data (K := K) n
    pair d x*(1-x/2) ≤ 1 ∧
    (x ≤ 2/3 → 1 ≤ triple d x*(1-x)^2) ∧
    quartet d x*(1-x/2)*(1-2*x/3)*(1-3*x/4) ≤ 1 := by
  let d := data (K := K) n
  obtain ⟨hp, ht, hk⟩ := identities n x
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := positiveCoefficients (K := K) n
  change 0 < d.u0 at ha
  change 0 ≤ d.v0 at hb
  change 0 ≤ d.v1 at hc
  change 0 ≤ d.w0 at hd
  change 0 ≤ d.w1 at he
  change 0 ≤ d.w2 at hf
  have pos := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ d.u0 by grind) hx)
    (OrderedRing.sq_nonneg (a := x-d.c))) (OrderedRing.sq_nonneg (a := x-3/4))
  refine ⟨?_, ?_, ?_⟩
  · grind
  · intro hu
    have hl : 0 ≤ linear d x := by
      unfold linear
      have := OrderedRing.mul_nonneg hb (show 0 ≤ 1-3*x/2 by grind)
      have := OrderedRing.mul_nonneg hc (show 0 ≤ 3*x/2 by grind)
      grind
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hx (OrderedRing.sq_nonneg (a := x-d.a)))
      (show 0 ≤ 2/3-x by grind)) hl
    grind
  · have hq : 0 ≤ quadratic d x := by
      unfold quadratic
      have := OrderedRing.mul_nonneg hd (OrderedRing.sq_nonneg (a := 1-x))
      have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg he hx) (show 0 ≤ 1-x by grind)
      have := OrderedRing.mul_nonneg hf (OrderedRing.sq_nonneg (a := x))
      grind
    have := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hx (OrderedRing.sq_nonneg (a := x-d.b))) hq
    grind
end Reed.Hermite
"""]
(Path(__file__).resolve().parent/'ReedConjecture/Hermite.lean').write_text('\n'.join(out))

