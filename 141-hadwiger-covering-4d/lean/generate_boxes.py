"""Generate exact binary partitions for the two Round 2 box covers."""
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from functools import cache
import runpy

root = Path(__file__).resolve().parent
r2 = runpy.run_path(str(root.parent / "verify_r2.py"))
strict = r2["strict_skeleton_cover"]()
nominal = [[tuple(F((4*x+F(1,2))//1,4) for x in s) for s in box] for box in strict[1:]]

def build(name, boxes, relation):
    D = lcm(*(x.denominator for b in boxes for s in b for x in s))
    boxes = [[(int(a*D),int(b*D)) for a,b in box] for box in boxes]
    def nat(k):
        return str(k) if k >= 0 else f"({k})"

    @cache
    def tree(region):
        active = [(idx, b) for idx,b in enumerate(boxes)
                  if all(lo <= d and c <= hi for (lo,hi),(c,d) in zip(b,region))]
        for idx,b in active:
            if all(lo <= c and d <= hi for (lo,hi),(c,d) in zip(b,region)):
                return f"(.leaf {idx})"
        cuts = []
        for j,(c,d) in enumerate(region):
            cuts_j = sorted({t for _,b in active for t in b[j] if c<t<d})
            for t in cuts_j:
                left = sum(b[j][0]<t and (c==d or b[j][1]>c) for _,b in active)
                right = sum(b[j][1]>t and (c==d or b[j][0]<d) for _,b in active)
                cuts.append((max(left,right),left+right,abs(2*t-c-d),j,t))
        _,_,_,j,t = min(cuts)
        l = list(region)
        r = list(region)
        l[j] = (l[j][0],t)
        r[j] = (t,r[j][1])
        return f"(.split {j} {nat(t)} {tree(tuple(l))} {tree(tuple(r))})"

    N = len(boxes)
    lines = ["import Hadwiger.Boxes", "", "namespace Hadwiger", "",
             f"namespace {name}", f"def denominator : ℤ := {D}", "",
             "private def table : Array GridBox := #["]
    for b in boxes:
        vec = lambda k: "!["+", ".join(str(s[k]) for s in b)+"]"
        lines.append("  ⟨"+vec(0)+", "+vec(1)+"⟩,")
    lines[-1] = lines[-1][:-1]+"]"
    lines += ["",f"def boxes (i : Fin {N}) : GridBox := table[i.val]'(by exact i.isLt)", ""]
    clauses = []
    for (i,a),(j,b) in r2["faces"]():
        reg = [(0,D)]*4
        reg[i] = (a*D,)*2
        reg[j] = (b*D,)*2
        ba,bb = ("true" if z else "false" for z in (a,b))
        f = f"square{i}{j}{a}{b}"
        lines += [f"private def {f} : Partition {N} :=", "  "+tree(tuple(reg)), ""]
        clauses.append(f"  | {i}, {j}, {ba}, {bb} => {f}")
    lines += [f"private def trees : Fin 4 → Fin 4 → Bool → Bool → Partition {N}"]+clauses+["  | _, _, _, _ => .leaf 0","",
        "set_option maxHeartbeats 0 in",
        "private theorem checked : ∀ i j a b, i < j → (trees i j a b).check boxes (face denominator i j a b) = true := by",
        "  decide", "",
        "theorem covers {x : Point} (hx : Skeleton x) : ∃ i, (boxes i).Contains denominator x :=",
        "  hx.cover denominator (by decide) boxes trees checked", "",
        f"theorem widths : ∀ i, (∀ k, (boxes i).lo k ≤ (boxes i).hi k) ∧ (boxes i).width {relation} denominator := by",
        "  decide", "", f"end {name}", "", "end Hadwiger", ""]
    (root/"Hadwiger"/(name+".lean")).write_text("\n".join(lines))
for args in [("StrictBoxes",strict,"<"),("QuarterBoxes",nominal,"=")]:
    build(*args)
