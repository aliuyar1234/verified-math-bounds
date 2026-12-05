"""Export the six exact reference partitions and their upper-bound witnesses."""

from fractions import Fraction
from pathlib import Path
import importlib.util
import sys


def load_source(root):
    spec = importlib.util.spec_from_file_location(
        "sofa_reference_input", root / "r2_cert.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def literal(value):
    value = Fraction(value)
    return f"Frac.ofPair ({value.numerator}) {value.denominator - 1}"


def export(cert, folder):
    original = cert.ordered_tangent

    def capture(angles, b, c, L, R):
        idx = len(paths)
        t = [s / co for co, s in angles]
        n = [co / s for co, s in angles]
        m = len(b)
        ap = [(n[i] - c[i] + b[i]) / (t[i] + n[i]) for i in range(m)]

        def primitive(i, x):
            return (
                t[i] * x * x / 2
                - b[i] * x
                - (t[i] + n[i]) * max(Fraction(0), x - ap[i]) ** 2 / 2
            )

        pot = [-primitive(i, L) for i in range(m)]
        for i in reversed(range(m)):
            for j in range(i):
                x = (n[i] - c[i] + b[j]) / (n[i] + t[j])
                if L < x < R and ap[i] <= x <= ap[j]:
                    pot[j] = max(pot[j], pot[i] + primitive(i, x) - primitive(j, x))
        M, route = cert.optimal(t, n, b, c, L, R)
        assert max(pot[i] + primitive(i, R) for i in range(m)) == M
        cuts = [L]
        active = {i: (lo, hi) for lo, hi, i in route}
        for i in reversed(range(m)):
            if i in active:
                left, right = active[i]
                assert cuts[-1] == left
                cuts.append(right)
            else:
                cuts.append(cuts[-1])
        assert cuts[-1] == R
        name = f"Plane{idx}"
        path = folder / f"{name}.lean"
        paths.append(path)
        fields = ",\n  ".join(
            "⟨" + ", ".join(literal(a) for a in row) + "⟩"
            for row in zip(t, n, b, c, pot)
        )
        boundaries = ",\n  ".join(literal(x) for x in cuts)
        block = f"""import AmbidextrousSofa.ReferenceData

namespace AmbidextrousSofa.Ordered.{name}

private def labels : Array LabelData := #[
  {fields}]

private def cuts : Array Frac := #[
  {boundaries}]

def reference : Reference {m - 1} where
  lab i := labels[i.val]!
  cuts i := cuts[i.val]!
  l := {literal(L)}
  r := {literal(R)}
  cap := {literal(M)}

set_option maxRecDepth 8192
set_option maxHeartbeats 0

"""
        for i in range(m):
            block += f"private theorem edges{i:02} : ∀ j, reference.edgeCheck {i} j=true := by decide +kernel\n"
        block += "\ntheorem valid : Reference.Valid reference where\n"
        for f in (
            "interval",
            "leftCut",
            "rightCut",
            "sorted",
            "positive",
            "ordered",
            "left",
            "right",
            "score",
        ):
            block += f"  {f} := by decide +kernel\n"
        block += "  edges i := by\n    fin_cases i\n"
        for i in range(m):
            block += f"    · exact edges{i:02}\n"
        block += f"\nend AmbidextrousSofa.Ordered.{name}\n"
        path.write_text(block)
        h, g, e = original(angles, b, c, L, R)
        pairs = ",\n  ".join(
            "(" + literal(x) + ", " + literal(y) + ")" for x, y in zip(g, e)
        )
        proof = f"""import AmbidextrousSofa.References.{name}
import AmbidextrousSofa.ReferenceCoefficients

namespace AmbidextrousSofa.Ordered.{name}

private def gradients : Array (Frac × Frac) := #[
  {pairs}]

def coefficients : Reference.Coefficients {m - 1} where
  constant := {literal(h)}
  left i := gradients[i.val]!.1
  right i := gradients[i.val]!.2

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem matching : Reference.Matches reference coefficients where
  left := by decide +kernel
  right := by decide +kernel
  offset := by decide +kernel

theorem supports (b c : Fin {m} → ℝ) :
    coefficients.constant.val+(∑ i, ((coefficients.left i).val*b i+(coefficients.right i).val*c i)) ≤
      totalEnergy reference.T reference.n b c reference.l.val reference.r.val :=
  Reference.matches_affine valid matching b c

end AmbidextrousSofa.Ordered.{name}
"""
        (folder / f"Affine{idx}.lean").write_text(proof)
        return h, g, e

    paths = []
    cert.ordered_tangent = capture
    try:
        cert.Core(2, cert.T, 18, cert.REFERENCE)
    finally:
        cert.ordered_tangent = original
    assert len(paths) == 6


if __name__ == "__main__":
    root = Path(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(exist_ok=True, parents=True)
    export(load_source(root), out)
