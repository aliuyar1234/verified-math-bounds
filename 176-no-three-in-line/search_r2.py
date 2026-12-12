#!/usr/bin/env python3
"""Numerical discovery for Track 176. The proof never imports this file.

Default: fit the density from a constant field at the retained 29 shape knots.
--joint: also search for alternative shape knots, starting from a circle.
--residues: run a small two-group clock experiment for moduli 2, 3, 4 and 6.
Requires NumPy, SciPy and a C++17 compiler. All intermediate files are local.
Prints a candidate to stdout. Only verify_r2.py can certify a table.
"""

import argparse
import ctypes as ct
import os
from fractions import Fraction
from math import gcd
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

# Set BLAS thread limits before the numerical modules load.
for variable in (
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
):
    os.environ[variable] = "1"

import numpy as np  # noqa: E402
from scipy.linalg import cho_factor, cho_solve  # noqa: E402
from scipy.linalg.blas import dsyrk  # noqa: E402

# The shape found by varying both the aspect ratios and the density.
# fmt: off
SHAPE = [2044647, 2044682, 2044697, 1924257, 1558667, 1230989, 983258,
         797843, 656809, 544892, 453676, 370518, 319261, 272210, 162526,
         116426, 110695, 117668, 139630, 133020, 53698, 51106, 51503,
         54251, 58568, 63228, 67195, 69905, 71231]

# fmt: on

# Ray traversal and derivatives. Units here are physical, with side length one.
TRACE = r"""
#include <algorithm>
#include <atomic>
#include <cmath>
#include <thread>
#include <vector>
using namespace std;

struct Sweep {
    int n, nv, ns;
    const int *index;
    const double *w;
    void ray(double x, double y, double dx, double dy, double B,
             double &score, double *grad, double &shape) const {
        double p=dx+dy, q=dx-dy, s=x+y, d=x-y;
        double A=p*p+B*q*q, u=-2*(s*p+B*d*q)/A;
        double left=min(u,0.), right=max(0.,u);
        double a=max(min(-x/dx,(1-x)/dx),min(-y/dy,(1-y)/dy));
        double b=min(max(-x/dx,(1-x)/dx),max(-y/dy,(1-y)/dy));
        int i=floor((x+(a+1e-10)*dx)*n), j=floor((y+(a+1e-10)*dy)*n);
        int sx=dx>0?1:-1, sy=dy>0?1:-1;
        double tx=((i+(dx>0))/double(n)-x)/dx;
        double ty=((j+(dy>0))/double(n)-y)/dy;
        double ux=abs(1/(n*dx)), uy=abs(1/(n*dy));
        int ids[2*64], count=0;
        double lengths[2*64], chord=0, derivative=0;
        while(a<b-1e-12 && i>=0 && i<n && j>=0 && j<n) {
            double e=min(tx,ty);
            double len=max(0.,min(e,left)-a)+max(0.,e-max(a,right));
            int id=index[i*n+j];
            if(len>1e-12) {
                ids[count]=id;
                lengths[count++]=len;
                chord+=len*w[id];
            }
            if(u>a && u<=e)
                derivative=(u>0?1.:-1.)*w[id]/A*(2*d*q+u*q*q);
            a=e;
            if(tx<=e+1e-12){i+=sx; tx+=ux;}
            if(ty<=e+1e-12){j+=sy; ty+=uy;}
        }
        score+=chord*chord;
        if(grad){
            for(int j=0;j<count;j++) grad[ids[j]]+=chord*lengths[j];
            shape+=chord*derivative;
        }
    }
};

extern "C" void trace(int count,int n,int nv,int ns,int workers,
                     const double *points,const int *index,const double *w,
                     const double *B,double *K,double *grad,double *shape) {
    Sweep sweep{n,nv,ns,index,w};
    double scale=3./(acos(-1.)*acos(-1.)*ns);
    atomic<int> next{0};
    vector<thread> threads;
    for(int k=0;k<workers;k++)threads.emplace_back([&]{
        int i;
        while((i=next.fetch_add(1))<count) {
            double x=points[2*i], y=points[2*i+1], val=0, dB=0;
            double *g=grad?grad+i*nv:nullptr;
            if(g)fill(g,g+nv,0.);
            for(int j=0;j<ns;j++) {
                double s=(j+.5)/ns;
                sweep.ray(x,y,1,s,B[i],val,g,dB);
                sweep.ray(x,y,1,-s,B[i],val,g,dB);
                sweep.ray(x,y,s,1,B[i],val,g,dB);
                sweep.ray(x,y,-s,1,B[i],val,g,dB);
            }
            K[i]=scale*val;
            if(g){
                shape[i]=2*scale*dB;
                for(int j=0;j<nv;j++)g[j]*=2*scale;
            }
        }
    });
    for(auto &t:threads)t.join();
}
"""


def compiler(tmp):
    path = Path(tmp) / "sweep.so"
    subprocess.run(
        [
            shutil.which("c++") or "c++",
            "-O3",
            "-march=native",
            "-ffast-math",
            "-std=c++17",
            "-shared",
            "-fPIC",
            "-x",
            "c++",
            "-",
            "-o",
            str(path),
        ],
        text=True,
        input=TRACE,
        check=True,
        env=dict(os.environ, TMPDIR=tmp),
    )
    trace = ct.CDLL(str(path)).trace
    trace.argtypes = [ct.c_int] * 5 + [ct.c_void_p] * 7
    trace.restype = None
    return trace


class Grid:
    def __init__(self, n, cap, trace):
        if not 2 <= n <= 64:
            raise ValueError("unsupported grid size")
        self.n, self.cap, self.trace = n, cap, trace
        i, j = np.triu_indices(n)
        self.nv = len(i)
        self.index = np.empty((n, n), np.int32)
        self.index[i, j] = self.index[j, i] = np.arange(self.nv)
        self.mass = np.where(i == j, 1.0, 2.0) / (n * n)
        self.lines = self.line_matrix()

    def line_matrix(self, modulus=None):
        n = self.n
        rows = []

        def add(row, step_sum):
            if modulus is None:
                rows.append(row)
                return
            # A coset meets the zero stripe in gcd(step_sum,modulus)
            # sites out of modulus, or misses it if that gcd exceeds one.
            g = gcd(step_sum, modulus)
            u = g / modulus
            rows.append(np.r_[(1 - u) * row, u * row])
            if g > 1:
                rows.append(np.r_[row, np.zeros_like(row)])

        for i in range(n):
            add(np.bincount(self.index[i], minlength=self.nv) / n, 1)
        for h in range(1, int(self.cap / 2) + 1):
            for b in range(1, h + 1):
                if gcd(b, h) != 1:
                    continue
                for sign, index in ((-1, self.index[:, ::-1]), (1, self.index)):
                    x = np.arange(n)[:, None] * b
                    y = np.arange(n)[None, :] * h
                    for c in range(-n * b + 1, n * h):
                        length = np.maximum(0, np.minimum(x + b, y + h - c) - np.maximum(x, y - c))
                        if length.sum() * self.cap < 1.999 * n * h * b:
                            continue
                        row = np.bincount(index.ravel(), weights=length.ravel(), minlength=self.nv)
                        add(row / (n * h * b), h + sign * b)
        return np.unique(np.array(rows), axis=0)

    def mesh(self, scale):
        return np.column_stack(np.triu_indices(self.n * scale + 1)) / (self.n * scale)

    def regularizer(self, first, mixed):
        basis = np.eye(self.nv)[self.index]
        v = (basis[1:, :] - basis[:-1, :]).reshape(-1, self.nv)
        m = np.diff(np.diff(basis, axis=1), axis=0).reshape(-1, self.nv)
        return (v.T @ v) / (self.n * self.n) * first + m.T @ m * mixed / self.n**2

    def risk(self, points, w, shape, slopes, derivatives=True):
        # Interpolate in squared radius and solve the nested level equation.
        pts = np.require(points, "d", "C")
        w = np.require(w, "d", "C")
        if w.shape != (self.nv,) or pts.shape != (len(pts), 2):
            raise ValueError("bad ray data")
        s = pts.sum(1)
        d2 = np.diff(pts, axis=1).ravel() ** 2
        k = len(shape) - 1
        lo, hi = s, np.full(len(s), 3.6)
        for _ in range(34):
            t = (lo + hi) * 0.5
            v = np.clip(t * k / 2, 0, k - 1.0e-10)
            i = np.int32(v)
            fraction = (v * v - i * i) / (2 * i + 1)
            diff = shape[i + 1] - shape[i]
            B = shape[i] + diff * fraction
            earlier = (s - t) * (s + t) + B * d2 > 0
            lo, hi = np.where(earlier, t, lo), np.where(earlier, hi, t)
        B = np.require(B, "d", "C")
        K = np.empty(len(pts))
        dB = np.empty(len(pts))
        g = np.empty((len(pts), self.nv)) if derivatives else None
        self.trace(
            len(pts),
            self.n,
            self.nv,
            slopes,
            4,
            pts.ctypes.data,
            self.index.ctypes.data,
            w.ctypes.data,
            B.ctypes.data,
            K.ctypes.data,
            g.ctypes.data if derivatives else None,
            dB.ctypes.data,
        )
        if not derivatives:
            return K
        # Implicit differentiation of r=S^2+B(r)D^2.
        dB /= 1 - diff * k * k / (4 * (2 * i + 1)) * d2
        h = np.zeros((len(K), len(shape)))
        h[np.arange(len(K)), i] = (1 - fraction) * dB
        h[np.arange(len(K)), i + 1] = fraction * dB
        return K, g, h


def qp(A, b, reward, H, lower, upper, seed, tol):
    """Primal-dual predictor-corrector for a strictly convex quadratic program."""
    m, n = A.shape
    x = np.clip(seed, lower + 1e-5, upper - 1e-5)
    rhs = np.r_[b, upper, -lower]

    def apply(u):
        return np.r_[A @ u, u, -u]

    def transpose(v):
        return A.T @ v[:m] + v[m : m + n] - v[m + n :]

    def length(u, du):
        return 1 / max(1.0, -(du / u).min())

    slack = np.maximum(rhs - apply(x), 0.01)
    price = 1e-4 / slack
    for _ in range(35):
        dual = H @ x - reward + transpose(price)
        primal = rhs - apply(x) - slack
        mu = (slack @ price) / len(slack)
        if max(abs(dual)) < tol and max(abs(primal)) < tol and mu < tol / len(slack):
            return x, price[:m]
        ratio = price / slack
        U = A * np.sqrt(ratio[:m])[:, None]
        mat = dsyrk(1, U.T, lower=1)
        mat += H
        mat.flat[:: n + 1] += ratio[m : m + n] + ratio[m + n :]
        fac = cho_factor(mat, lower=True, check_finite=False, overwrite_a=True)

        def step(cs):
            dx = cho_solve(fac, -dual + transpose(primal * ratio + cs), check_finite=False)
            ds = primal - apply(dx)
            dy = -cs - ds * ratio
            return dx, ds, dy, length(slack, ds), length(price, dy)

        dx, ds, dy, ap, ad = step(price)
        trial = (slack + ap * ds) @ (price + ad * dy) / len(slack)
        sigma = (trial / mu) ** 3
        dx, ds, dy, ap, ad = step(price + (ds * dy - sigma * mu) / slack)
        x += 0.997 * ap * dx
        slack += 0.997 * ap * ds
        price += 0.997 * ad * dy
    raise ArithmeticError("quadratic step did not converge")


def discover(trace):
    """Jointly adjust the shape and density on a smaller grid."""
    grid = Grid(28, 7.99, trace)
    points = grid.mesh(2)
    w = np.full(grid.nv, 1.4)
    shape = np.ones(29)
    knots = len(shape)
    lines = grid.lines / 2
    reg = grid.regularizer(0.00032, 0)
    diff = np.diff(np.eye(knots), axis=0)
    shape_penalty = diff.T @ diff * 0.000012
    slope_rhs = np.diff(np.linspace(0, 2, knots) ** 2) * 0.7
    line_rows = np.c_[lines, np.zeros((len(lines), knots))]
    slope_rows = np.c_[np.zeros((knots - 1, grid.nv)), diff]
    upper = np.full(knots, 7.8)
    upper[-1] = 1.0
    for j in range(78):
        k, grad, h = grid.risk(points, w, shape, 140)
        active = k > (0.35 if j < 2 else 0.85 if j < 4 else 0.946 if j < 7 else 0.974)
        keep = lines @ w > (0.2 if j < 2 else 0.6 if j < 5 else 0.77)
        if j < 2:
            h.fill(0)
        divisor = 2 * np.sqrt(k[active])[:, None]
        h = h[active] / divisor
        A = np.vstack([line_rows[keep], np.c_[grad[active] / divisor, h], slope_rows])
        rhs = np.r_[np.ones(keep.sum()), 1 + h @ shape, slope_rhs]
        rate = 0.00017 * (2 if j < 5 else 1)
        H = np.zeros((grid.nv + knots, grid.nv + knots))
        H[: grid.nv, : grid.nv] = reg + np.diag(0.08 * grid.mass)
        H[grid.nv :, grid.nv :] = shape_penalty + np.eye(knots) * rate
        reward = np.r_[grid.mass + 0.08 * grid.mass * w, rate * shape]
        lo = np.r_[np.zeros(grid.nv), np.maximum(0.0626, shape - 0.2)]
        hi = np.r_[np.full(grid.nv, grid.cap), np.minimum(upper, shape + 0.2)]
        fit, _ = qp(A, rhs, reward, H, lo, hi, np.r_[w, shape], 1e-7 if j < 5 else 2e-8)
        w += 0.73 * (fit[: grid.nv] - w)
        if j >= 2:
            shape += 0.6 * (fit[grid.nv :] - shape)
        if j % 10 == 0 or j == 77:
            print("joint", j, "sampled mass", w @ grid.mass, file=sys.stderr, flush=True)
    return np.rint(shape * 262144).astype(int).tolist()


def fit_density(grid, shape, target):
    """Refine the density, retaining active cuts and adding new worst pivots."""
    n = grid.n
    w = np.full(grid.nv, 1.4)
    reg = grid.regularizer(0.00024, 0.006)
    lines = grid.lines / (2 - 0.00005)
    points = grid.mesh(2)
    retained = points
    slopes = 192
    for j in range(20):
        if j in (13, 16, 18):
            samples = grid.mesh({13: 5, 16: 8, 18: 12}[j])
            k = grid.risk(samples, w, shape, 307, False)
            cell = np.int64(np.floor(samples * (2 * n)))
            ids = cell[:, 0] * (2 * n + 1) + cell[:, 1]
            peak = np.full((2 * n + 1) ** 2, -1.0)
            np.maximum.at(peak, ids, k)
            extra = samples[(k == peak[ids]) & (k > 0.968)]
            points = np.unique(np.vstack([retained, extra]), axis=0)
            if j >= 16:
                slopes = 384

        k, grad, _ = grid.risk(points, w, shape, slopes)
        active = k > (0.35 if j < 2 else 0.92 if j <= 3 else 0.985)
        keep = lines @ w > (0.2 if j < 2 else 0.6 if j < 5 else 0.82)
        A = np.vstack([lines[keep], grad[active] / (2 * np.sqrt(k[active])[:, None])])
        rhs = np.r_[np.ones(keep.sum()), np.full(active.sum(), np.sqrt(target))]
        rate = 0.1 if j < 4 else 0.06
        H = reg + np.diag(rate * grid.mass)
        reward = grid.mass + rate * grid.mass * w
        fit, prices = qp(A, rhs, reward, H, np.zeros(grid.nv), np.full(grid.nv, grid.cap), w, 3e-8)
        w = w + 0.86 * (fit - w)
        retained = points[active][prices[keep.sum() :] > 1.0e-9]
        print(
            "density", j, "sampled mass", w @ grid.mass, "cuts", len(A), file=sys.stderr, flush=True
        )
    return np.rint(65536 * w[grid.index]).astype(int)


def stripe_forms(q):
    """Average squared coset means for stripes of fixed i+j modulo q."""
    steps = [gcd(a + b, q) for a in range(q) for b in range(q) if gcd(a, b, q) == 1]
    forms = set()
    for t in range(q):
        counts = [g if t % g == 0 else 0 for g in steps]
        forms.add((int(t == 0), sum(counts), sum(u * u for u in counts)))
    for group, first, second in sorted(forms):
        mean = first / (q * len(steps))
        square = second / (q * q * len(steps))
        yield group, 1 - 2 * mean + square, mean - square, square


def stripe_rays(grid, points, slopes, shift):
    """Two sparse chord maps per pivot group. No certification uses this."""
    from scipy.sparse import csr_matrix

    shape = np.array(SHAPE) / 262144
    knots = np.linspace(0, 2, len(shape)) ** 2
    S, D = points.sum(1), points[:, 0] - points[:, 1]
    lo, hi = S, np.full(len(S), 2.0)
    for _ in range(50):
        t = (lo + hi) * 0.5
        after = S * S + np.interp(t * t, knots, shape) * D * D > t * t
        lo, hi = np.where(after, t, lo), np.where(after, hi, t)

    # All line events sorted in the signed ray parameter.
    s = (np.arange(slopes) + 0.5) / slopes
    dx = np.tile(np.r_[np.ones(2 * slopes), s, -s], len(points))
    dy = np.tile(np.r_[s, -s, np.ones(2 * slopes)], len(points))
    x, y = np.repeat(points, 4 * slopes, axis=0).T
    edges = np.linspace(0, 1, grid.n + 1)
    cuts = np.sort(
        np.c_[(edges - x[:, None]) / dx[:, None], (edges - y[:, None]) / dy[:, None]], axis=1
    )
    mid = (cuts[:, :-1] + cuts[:, 1:]) * 0.5
    i, j = (
        np.floor((x[:, None] + mid * dx[:, None]) * grid.n),
        np.floor((y[:, None] + mid * dy[:, None]) * grid.n),
    )
    row, seg = np.nonzero((0 <= i) & (i < grid.n) & (0 <= j) & (j < grid.n))
    col = grid.index[i[row, seg].astype(int), j[row, seg].astype(int)]
    a, b = cuts[row, seg], cuts[row, seg + 1]
    p, q = dx + dy, dx - dy

    # Group 0 uses radius plus a triangular bump. Group 1 keeps the original radius.
    def chord(level, own):
        r = np.repeat(level**2, 4 * slopes)
        B = np.interp(r, knots, shape)
        A = p * p + B * q * q
        L = (x + y) * p + B * (x - y) * q
        if own:
            u = -2 * L / A
            left, right = np.minimum(0, u), np.maximum(0, u)
        else:
            disc = L * L - A * ((x + y) ** 2 + B * (x - y) ** 2 - r)
            sq = np.sqrt(np.maximum(0, disc))
            left, right = (-L - sq) / A, (-L + sq) / A
        lengths = np.maximum(0, np.minimum(b, left[row]) - a) + np.maximum(
            0, b - np.maximum(a, right[row])
        )
        out = csr_matrix((lengths, (row, col)), shape=(len(x), grid.nv))
        out.eliminate_zeros()
        return out

    common = chord(t, True)
    if shift == 0:
        return [(common, common), (common, common)]
    base = np.array([0.0, 0.2, 0.4, 2.0])
    bumped = base + np.array([0.0, shift, 0.0, 0.0])
    return [
        (common, chord(np.interp(t, base, bumped), False)),
        (chord(np.interp(t, bumped, base), False), common),
    ]


def stripe_fit(grid, q, rows, maps, slopes):
    """Fit separate densities for i+j=0 and its complement, testing all types."""
    from scipy.sparse import csr_matrix

    count = maps[0][0].shape[0] // (4 * slopes)
    scale = 3 / (np.pi**2 * slopes)
    forms = list(stripe_forms(q))
    freqs = np.array([1 - 1 / q, 1 / q])
    mass = np.kron(freqs, grid.mass)
    reg = np.kron(np.diag(freqs), grid.regularizer(0.0004, 0))
    w = np.full(2 * grid.nv, 1.4)
    ptr = np.arange(count + 1) * (4 * slopes)
    idx = np.arange(ptr[-1])

    def risk(w):
        scores, gradients = [], []
        for group, aa, ab, bb in forms:
            A, B = maps[group]
            u, v = A @ w[: grid.nv], B @ w[grid.nv :]
            c, d = aa * u + ab * v, ab * u + bb * v
            scores.append(scale * (u * c + v * d).reshape(count, -1).sum(axis=1))

            def project(z, L):
                return (csr_matrix((z, idx, ptr), shape=(count, len(idx))) @ L).toarray()

            gradients.append(2 * scale * np.c_[project(c, A), project(d, B)])
        return np.concatenate(scores), np.vstack(gradients)

    for step in range(18):
        k, grad = risk(w)
        active = k > (0.35 if step < 2 else 0.8 if step < 5 else 0.925)
        keep = rows @ w > (0.25 if step < 2 else 0.65)
        A = np.vstack([rows[keep], grad[active] / (2 * np.sqrt(k[active])[:, None])])
        H = reg + np.diag(0.10 * mass)
        fit, _ = qp(
            A,
            np.ones(len(A)),
            mass + 0.10 * mass * w,
            H,
            np.zeros_like(w),
            np.full_like(w, grid.cap),
            w,
            1e-7,
        )
        w += 0.8 * (fit - w)
    # Keep every displayed numerical candidate strictly inside the sampled constraints.
    # This gives no guarantee between pivots or slope nodes.
    peak = risk(w)[0].max()
    load = (rows @ w).max()
    scale_down = 0.99999 / max(1.0, np.sqrt(peak), load)
    return (w @ mass) * scale_down, peak * scale_down**2, 2 * load * scale_down


def stripe_search():
    """Reproducible small-grid comparison. Printed outputs are sampled only."""
    grid = Grid(10, 7.99, None)
    points = grid.mesh(3)
    slopes = 96
    rows = {q: grid.line_matrix(q) / 2 for q in (2, 3, 4, 6)}
    print("Sampled only. Columns are modulus, radius bump, mass, peak risk, peak line load.")
    for shift in (0, 0.01, 0.03, 0.06):
        maps = stripe_rays(grid, points, slopes, shift)
        for q, lines in rows.items():
            val, k, line = stripe_fit(grid, q, lines, maps, slopes)
            print(f"{q} {shift:.2f} {val:.9f} {k:.7f} {line:.7f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--residues", action="store_true", help="compare shifted clocks by residue class"
    )
    modes.add_argument("--joint", action="store_true", help="start a new shape search")
    parser.add_argument("--grid", type=int, default=52)
    parser.add_argument("--target", type=float, default=0.99884)
    args = parser.parse_args()
    if args.residues:
        stripe_search()
        return
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        trace = compiler(tmp)
        beta = discover(trace) if args.joint else SHAPE
        grid = Grid(args.grid, 7.99, trace)
        table = fit_density(grid, np.array(beta) / 262144, args.target)
    print("BETA =", beta)
    print("UPPER = (")
    for j, row in enumerate(table):
        print("    (" + ", ".join(map(str, row[j:])) + ",),")
    print(")")
    mass = Fraction(int(table.sum()), grid.n**2 * 65536)
    print(f"EXPECTED = Fraction({mass.numerator}, {mass.denominator})")


if __name__ == "__main__":
    main()
