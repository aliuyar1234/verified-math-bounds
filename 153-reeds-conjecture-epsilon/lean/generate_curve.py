from collections import defaultdict
from pathlib import Path
from math import comb
from fractions import Fraction

# Coefficients of homogeneous polynomials in r, (t-r), (1-t).
def mono(x,y,z,c=1):return {(x,y,z):c}
def add(*ps):
    out=defaultdict(int)
    for p in ps:
        for i,k in p.items():out[i]+=k
    return {i:k for i,k in out.items() if k}
def mul(a,b):
    return add(*(mono(*(x+y for x,y in zip(i,j)),c*d) for i,c in a.items() for j,d in b.items()))
def power(a,k):
    b=mono(0,0,0)
    for i in range(k): b=mul(b,a)
    return b
def poly(a,s,cs):
    return add(*(mul(mono(0,0,0,c),mul(power(a,i),power(s,len(cs)-1-i))) for i,c in enumerate(cs) if c))
x=mono(1,0,0);d=mono(0,1,0);z=mono(0,0,1);y=add(x,d);s=add(y,z)
def num(x):return poly(x,s,[0,0,6,-5,5,-3,1])
def den(x):return poly(x,s,[2,-1,1])
p=add(mul(num(y),den(x)),mul(mono(0,0,0,-1),mul(num(x),den(y))))
assert min(p.values())>0 and min(j for i,j,k in p)>0

# Evaluate the positive polynomial using nested Horner evaluation and reuse its positivity proof.
def horner(items,level=0):
    if level==3:return str(sum(items.values()))
    var=['x','d','z'][level]
    if not items:return '0'
    sub=lambda i:{k:c for k,c in items.items() if k[level]==i}
    k=max(k[level] for k in items)
    e=horner(sub(k),level+1)
    for i in range(k-1,-1,-1):
        m=sub(i);e=f'({var}*{e}'+(f'+{horner(m,level+1)}' if m else '')+')'
    return e
q={(i,j-1,k):c for (i,j,k),c in p.items()}
assert all(j>=0 for i,j,k in q)
source='''import ReedConjecture.Analysis
namespace Reed.Curve
open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def n (r : K) := 6*r^2-5*r^3+5*r^4-3*r^5+r^6
def d (r : K) := 2-r+r^2
def smooth (r : K) := r^2/2-r^3/6+r^2*(r-r^2)^2/(6*d r)
def differenceFactor (x d z : K) := EXPR

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem difference_identity (r t : K) :
    n t*d r-n r*d t = (t-r)*differenceFactor r (t-r) (1-t) := by
  unfold n d differenceFactor
  grind

private theorem plus_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind

theorem smooth_numerator (r : K) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 < d r ∧ smooth r*(6*d r) = n r := by
  have hh := overlapRange r hr hr'
  have hd : 0 < d r := by unfold d; grind
  have den : 6*d r ≠ 0 := by grind
  have hh' := Field.div_mul_cancel (x := r^2*(r-r^2)^2) den
  exact ⟨hd,by unfold smooth n; unfold d at *; grind⟩

theorem monotone_smooth (r t : K) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    smooth r ≤ smooth t := by
  have hd : 0 ≤ t-r := by grind
  have hz : 0 ≤ 1-t := by grind
  have pos : 0 ≤ differenceFactor r (t-r) (1-t) := by
    unfold differenceFactor
    repeat first | assumption | apply plus_nonneg | apply OrderedRing.mul_nonneg | solve | grind
  have p := OrderedRing.mul_nonneg hd pos
  have eq := difference_identity r t
  obtain ⟨R,er⟩ := smooth_numerator r hr (by grind : r ≤ 1)
  obtain ⟨T,et⟩ := smooth_numerator t (by grind : 0 ≤ t) ht
  apply Classical.byContradiction
  intro hn
  have opp := OrderedRing.mul_pos
    (OrderedRing.mul_pos (show 0 < smooth r-smooth t by grind) R) T
  have h : smooth r*(6*d r)*d t-smooth t*(6*d t)*d r = n r*d t - n t*d r := by rw [er,et]
  grind

variable [DecidableLE K]
def positive (x : K) := if 0 ≤ x then x else 0
def continuous (r : K) := smooth r + positive (6*r^2-5)/30 + positive (15*r^2-14)/840
theorem endpoint : continuous (K := K) 1 = 103/280 := by
  unfold continuous smooth positive d
  split <;> split <;> grind

theorem monotone_continuous (r t : K) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    continuous r ≤ continuous t := by
  have H := monotone_smooth r t hr hrt ht
  have := OrderedRing.mul_nonneg (show 0 ≤ t-r by grind) (show 0 ≤ t+r by grind)
  unfold continuous positive
  repeat split
  all_goals grind
end Reed.Curve
'''.replace('EXPR',horner(q))
(Path(__file__).resolve().parent/'ReedConjecture/Curve.lean').write_text(source)

